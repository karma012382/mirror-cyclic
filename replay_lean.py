"""Independent replay of the compiled proof. Run it in this directory after `lake build`.

    python -I -B -X utf8 replay_lean.py
    python -I -B -X utf8 replay_lean.py --all

The first form covers the 141 modules of Classification with everything they use, and so the main theorem. The second
form adds a pass over all 217 modules. It takes much longer, because the kernels then also evaluate the explicit
collisions that the main theorem does not need.

1. A Lean program walks through the bodies of all declarations. It collects every constant they reach and every axiom
   among them.
2. `leanexport` writes the proof to a text file. The names in the file are compared with the list from step 1.
3. `leanchecker` replays the file with the Lean kernel, and `nanoda_bin` checks it with an independent kernel that
   accepts only the three standard axioms.
4. Three controls must fail. nanoda must reject the file when no axiom is allowed, and both checkers must reject
   it when the proof of one theorem is replaced by the proof of another.

All tools belong to the Lean toolchain. Temporary files use about 1 GB. The exit code is 0 if everything agrees.
"""
import json
import os
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = "MirrorCyclic.Classification.Complete"
STANDARD = ["Classical.choice", "Quot.sound", "propext"]
# scope -> modules, own declarations, constants reached, declarations in the export
EXPECTED = {"MirrorCyclic.Classification": (141, 2466, 38159, 38770), "MirrorCyclic": (217, 4822, 39491, 40089)}

WALK = r'''
import Lean
open Lean

def parts : ConstantInfo → Array Name
  | .axiomInfo v | .quotInfo v => v.type.getUsedConstants
  | .defnInfo v | .thmInfo v | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => v.type.getUsedConstants.push v.induct
  | .recInfo v => v.rules.foldl (fun a r => (a ++ r.rhs.getUsedConstants).push r.ctor)
      (v.type.getUsedConstants ++ v.all.toArray)

def compiled (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.defnInfo v) => v.safety != .safe
  | some i => i.isUnsafe
  | none => true

unsafe def main (args : List String) : IO UInt32 := do
  let [root, scope, out] := args | return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root.toName }] {}
  let mut own : Array Name := #[]
  let mut modules := 0
  for (m, i) in env.header.moduleNames.zipIdx do
    if scope.toName.isPrefixOf m then
      modules := modules + 1
      own := own ++ env.header.moduleData[i]!.constNames.filter fun c => !compiled env c
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  let mut stack := own
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | throw (IO.userError s!"unknown constant {c}")
    if compiled env c then throw (IO.userError s!"unsafe constant {c}")
    for d in parts info do
      if d != c then used := used.insert d
      if !seen.contains d then stack := stack.push d
  let text (a : List Name) := String.intercalate "\n" (a.map fun n => n.toString (escape := false)) ++ "\n"
  IO.FS.writeFile (out ++ ".own") (text own.toList)
  IO.FS.writeFile (out ++ ".top") (text (own.toList.filter fun c => !used.contains c))
  IO.FS.writeFile (out ++ ".all") (text seen.toList)
  IO.println s!"{modules}"
  return 0
'''


def need(condition, message):
    if not condition:
        raise SystemExit("FAILED " + message)


def run(*command, **options):
    return subprocess.run(["lake", "env", *map(str, command)], cwd=HERE, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **options)


def read_export(path):
    """Return the kind of every exported declaration, and the lines of the theorems."""
    names, kinds, theorems = {0: ""}, {}, {}
    with path.open(encoding="utf-8") as lines:
        for number, line in enumerate(lines):
            item = json.loads(line)
            if "in" in item:
                part = item.get("str") or item.get("num")
                names[item["in"]] = (names[part["pre"]] + "." + str(part.get("str", part.get("i")))).lstrip(".")
            for kind in ("thm", "def", "opaque", "axiom", "quot"):
                if isinstance(item.get(kind), dict) and "name" in item[kind]:
                    kinds[names[item[kind]["name"]]] = kind
                    if kind == "thm":
                        theorems[names[item[kind]["name"]]] = (number, item[kind])
            if "inductive" in item:
                for kind in ("types", "ctors", "recs"):
                    for entry in item["inductive"][kind]:
                        kinds[names[entry["name"]]] = kind
    return kinds, theorems


def nanoda(folder, export, allowed):
    settings = folder / "nanoda.json"
    settings.write_text(json.dumps(dict(
        export_file_path=str(export), use_stdin=False, num_threads=1, permitted_axioms=allowed,
        unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
        print_success_message=True, pp_to_stdout=True)), encoding="utf-8")
    return run("nanoda_bin", settings)


def replay(folder, scope):
    walk = folder / "Walk.lean"
    walk.write_text(WALK, encoding="utf-8")
    base = folder / "names"
    result = run("lean", "--run", walk, ROOT, scope, base)
    need(result.returncode == 0, "walk: " + result.stdout[-400:])
    modules = int(result.stdout.split()[-1])
    own, top, reached = ((folder / ("names" + s)).read_text("utf-8").split("\n")[:-1] for s in (".own", ".top", ".all"))
    export = folder / "proof.ndjson"
    with export.open("wb") as out:
        result = subprocess.run(["lake", "env", "leanexport", ROOT, "--", *top], cwd=HERE, stdout=out,
                                stderr=subprocess.PIPE)
    need(result.returncode == 0 and b"PANIC" not in result.stderr, "leanexport: " + result.stderr.decode()[-400:])
    kinds, theorems = read_export(export)
    missing = set(reached) - set(kinds)
    extra = Counter(kinds[n] for n in set(kinds) - set(reached))
    axioms = sorted(n for n, kind in kinds.items() if kind == "axiom")
    print(f"{scope}: modules {modules}, declarations {len(own)}, reached {len(reached)}, exported {len(kinds)}, "
          f"added by the exporter {dict(extra)}, axioms {axioms}", flush=True)
    need(not missing, f"names missing from the export: {sorted(missing)[:5]}")
    need(axioms == STANDARD, "unexpected axioms")
    need(set(extra) <= {"recs"}, "unexpected additions by the exporter")
    need((modules, len(own), len(reached), len(kinds)) == EXPECTED[scope], "counts differ from the expected ones")
    result = run("leanchecker", "--from-export", export)
    need(result.returncode == 0, "leanchecker: " + result.stdout[-400:])
    print("  leanchecker:", result.stdout.strip().splitlines()[-1], flush=True)
    result = nanoda(folder, export, STANDARD)
    success = f"Checked {len(kinds)} declarations with no errors"
    need(result.returncode == 0 and success in result.stdout, "nanoda: " + result.stdout[-400:])
    print("  nanoda:", success, flush=True)
    return export, theorems


def controls(folder, export, theorems):
    result = nanoda(folder, export, [])
    need(result.returncode != 0 and "unpermitted axiom" in result.stdout, "the run without axioms was accepted")
    print("  control, no axiom allowed: rejected", flush=True)
    target, donor = "Classification.allNatural", "Classification.fourSquare"
    line, item = theorems[target]
    changed = folder / "changed.ndjson"
    with export.open("rb") as source, changed.open("wb") as out:
        for number, text in enumerate(source):
            if number == line:
                text = json.dumps({"thm": dict(item, value=theorems[donor][1]["value"])}).encode() + b"\n"
            out.write(text)
    for name, result in (("leanchecker", run("leanchecker", "--from-export", changed)),
                         ("nanoda", nanoda(folder, changed, STANDARD))):
        need(result.returncode != 0, name + " accepted a wrong proof")
        print(f"  control, wrong proof of {target}: rejected by {name}", flush=True)


def main():
    os.environ["LEAN_NUM_THREADS"] = "1"
    for scope in list(EXPECTED)[:2 if "--all" in sys.argv[1:] else 1]:
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            export, theorems = replay(folder, scope)
            if scope.endswith("Classification"):
                controls(folder, export, theorems)
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
