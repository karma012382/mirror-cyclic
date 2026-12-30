"""Exact integer checks for the statements of the paper that are outside the Lean theorem.

    python -I -B -X utf8 verify.py               exit code 0
    python -I -B -X utf8 verify.py --force-fail  exit code 1 (one expected value is changed)

Sections
  source   the Lean tree: 217 modules, import closure, no placeholders, wording of the theorem
  sieve    Table 1 against (A), (O) and the primitive column for every n up to 200000
  shapes   the same comparison for the 194480 exponent patterns of Section 2, and with the Lean definition of the table
  cases    the hypotheses of the elimination theorems in Table 2 against Table 1
  words    the collisions of Table 3 as explicit 0/1 words
Only the standard library is used. No floating point operation occurs.
"""
import ast
import re
import sys
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORCE = "--force-fail" in sys.argv[1:]
BAD = 0


def check(name, got, want):
    global BAD
    ok = got == want
    BAD += not ok
    print(("ok   " if ok else "BAD  ") + name + ("" if ok else f"  got={str(got)[:160]} want={str(want)[:160]}"),
          flush=True)


# ---------------------------------------------------------------- the Lean tree
def plain(text):
    """Remove Lean comments. The sources contain no strings with comment marks."""
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif two == "-/" and depth:
            depth, i = depth - 1, i + 2
        elif two == "--" and not depth:
            i = (text.find("\n", i) + len(text) + 1) % (len(text) + 1)
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


def source():
    lib = HERE.joinpath("MirrorCyclic")
    raw = {"MirrorCyclic." + ".".join(p.relative_to(lib).with_suffix("").parts): p.read_text("utf-8")
           for p in lib.rglob("*.lean")}
    check("Lean modules", len(raw), 217)
    check("Lean lines", sum(t.count("\n") for t in raw.values()), 23444)
    code = {m: plain(t) for m, t in raw.items()}
    deps = {m: re.findall(r"^import (\S+)$", t, re.M) for m, t in code.items()}
    check("imports outside the tree and Mathlib",
          sorted({d for ds in deps.values() for d in ds if d not in code and not d.startswith("Mathlib.")}), [])
    seen, todo = set(), ["MirrorCyclic.Classification.Complete"]
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo += [d for d in deps[m] if d in code]
    check("modules reached from Classification.Complete", len(seen), 217)
    words = re.compile(r"(?<![\w.])(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern|opaque|"
                       r"csimp|debug|run_cmd|run_tac|unsafeCast|elab|macro)(?!\w)")
    check("placeholders and trust extensions", sorted({(m, w) for m, t in code.items() for w in words.findall(t)}), [])
    flat = {m: " ".join(t.split()) for m, t in code.items()}
    paper = HERE.joinpath("MANUSCRIPT.md").read_text("utf-8")
    items = [" ".join(s.split()) for block in re.findall(r"^```lean\n(.*?)^```$", paper, re.M | re.S)
             for s in re.split(r"^(?=def |theorem )", block, flags=re.M) if s.strip()]
    check("theorem and definitions quoted in the paper", len(items), 10)
    for s in items:
        check("quoted as in the source: " + s.split()[1], [t.count(s) for t in flat.values() if s in t], [1])


# ---------------------------------------------------------------- Table 1
def shape(f):
    odd = {p: e for p, e in f.items() if p != 2}
    ex = sorted(odd.values(), reverse=True)
    small = len(odd) == 3 and odd.get(3) == 1 and odd.get(5) == 1
    cube = len(odd) == 3 and odd.get(3) == 3 and ex == [3, 1, 1]
    return f.get(2, 0), odd, len(odd), sum(ex), sum(min(2, e) for e in ex), ex, small, cube


def table(f):
    """The middle column of Table 1."""
    a, odd, d, w, t, ex, E, F = shape(f)
    if a == 0:
        if w == 7:
            return (ex in ([1] * 7, [2] + [1] * 5, [2, 2, 1, 1, 1], [2, 2, 2, 1])
                    or ex in ([3, 1, 1, 1, 1], [3, 2, 1, 1]) and min(p for p in odd if odd[p] == 3) >= 7)
        return w >= 8 and d >= 4 and t >= 6
    if a == 1:
        return d >= 3 and w >= 5 and not E and not F
    if a == 2:
        return d >= 3 and w >= 5
    if a == 3:
        return d >= 3 and w >= 4 and not (E and w == 4)
    if a == 4:
        return d >= 2 and w >= 4 and not (ex == [3, 1] and odd.get(3) == 3)
    if a == 5:
        return d >= 2 and w >= 4
    return d >= 2 and w >= 3


def lean_table():
    """The definition Factors.positive, read from the Lean source and turned into a Python function."""
    text = plain(HERE.joinpath("MirrorCyclic", "Construction", "Arithmetic.lean").read_text("utf-8"))
    body = dict(re.findall(r"^def (weight|capped|smallPair|E|exceptionF|positive) :=\s(.*?)(?=^def |^\s*$)", text, re.M | re.S))
    code = body["positive"]
    for name in ("E", "exceptionF", "smallPair", "capped", "weight"):
        code = re.sub(r"F\." + name + r"\b", lambda m: "(" + body[name].strip() + ")", code)
    code = re.sub(r"min F\.(\w) 2", r"min(\1,2)", code)
    for a, b in ((r"F\.(\w)\b", r"\1"), ("=", "=="), ("≥", ">="), ("≤", "<="), ("∧", " and "), ("∨", " or "), ("¬", " not ")):
        code = re.sub(a, b, code)
    rows = eval("lambda s,i,j,k,l,u,v,w,a,b,c: " + " ".join(code.split()), {"min": min, "__builtins__": {}})

    def test(f):
        """The set of values over all orders of the primes with equal exponents."""
        odd = {p: e for p, e in f.items() if p != 2}
        ex = sorted(odd.values(), reverse=True) + [0] * 7
        free = {p: 0 for p in (101, 103, 107)}
        out = set()
        for a in [p for p, e in {**odd, **free}.items() if e == ex[0]]:
            for b in [p for p, e in {**odd, **free}.items() if e == ex[1] and p != a]:
                for c in [p for p, e in {**odd, **free}.items() if e == ex[2] and p != a and p != b]:
                    out.add(bool(rows(f.get(2, 0), *ex[:7], a, b, c)))
        return out
    return test


def primitive(f):
    """The last column of Table 1."""
    if not table(f):
        return False
    a, odd, d, w, t, ex, E, F = shape(f)
    if a == 0:
        if w == 7:
            return True
        if ex in ([4, 1, 1, 1, 1], [4, 2, 1, 1]):
            return min(p for p in odd if odd[p] == 4) in (3, 5)
        return ex == [3, 3, 1, 1] and sorted(p for p in odd if odd[p] == 3) == [3, 5]
    if a == 1:
        return w == 5 or ex == [4, 1, 1] and odd.get(3) == 4
    if a == 2:
        return w == 5 and (E or F)
    if a == 3:
        return w == 4
    if a == 4:
        return (ex == [3, 1] and odd.get(3) != 3 or ex == [2, 2] or E and w == 4
                or ex == [4, 1] and odd.get(3) == 4)
    if a == 5:
        return ex == [3, 1] and odd.get(3) == 3
    return a == 6 and w == 3


def value(f):
    r = 1
    for p, e in f.items():
        r *= p ** e
    return r


def remove(f, *primes):
    g = dict(f)
    for p in primes:
        if g.get(p, 0) == 0:
            return None
        g[p] -= 1
    return {p: e for p, e in g.items() if e}


CORES = [(2, 2, 3), (2, 2, 2, 2), (2, 3, 3), (2, 2, 5), (2, 3, 5), (2, 5, 5)]


def test_a(f):
    """(A) after the reduction to prime g, u, v and to a divisibility-minimal k."""
    odd = [p for p in f if p != 2]
    for u, v in combinations(odd, 2):
        for g in odd:
            r = remove(f, g, u, v)
            if r is None:
                continue
            for k in CORES + [(2, p) for p in odd if p >= 7]:
                if not {g, u, v} & set(k):
                    q = remove(r, *k)
                    if q is not None and value(q) >= 4:
                        return True
    return False


def test_o(f):
    """(O): two coprime triples p*A*B and q*C*D with cofactor at least 7."""
    triples = {}
    for a, b in combinations(f, 2):
        for p in f:
            if remove(f, p, a, b) is not None:
                triples[p * a * b] = (p, a, b)
    for h, k in combinations(triples.values(), 2):
        if not set(h) & set(k):
            q = remove(f, *h, *k)
            if q is not None and value(q) >= 7:
                return True
    return False


def factorization_test(f):
    return test_a(f) if f.get(2) else test_o(f)


def sieve():
    size = 200000
    low = list(range(size + 1))
    i = 2
    while i * i <= size:
        if low[i] == i:
            for j in range(i * i, size + 1, i):
                if low[j] == j:
                    low[j] = i
        i += 1
    pos = bytearray(size + 1)
    first, wrong, column, lemmas = [], 0, 0, 0
    for n in range(1, size + 1):
        f, m = {}, n
        while m > 1:
            f[low[m]] = f.get(low[m], 0) + 1
            m //= low[m]
        pos[n] = table(f)
        wrong += bool(pos[n]) != factorization_test(f)
        minimal = bool(pos[n]) and not any(pos[n // p] for p in f)
        column += minimal != primitive(f)
        if minimal:
            first.append(n)
        if n % 2 == 0 and n <= 100000:
            lemmas += bool(pos[n]) == bool(eliminated(f))
    check("n <= 200000: Table 1 and the factorizations (A), (O)", wrong, 0)
    check("n <= 200000: primitive column and minimal positive orders", column, 0)
    check("n <= 200000: multiples of positive orders",
          sum(not pos[k] for n in range(1, size + 1) if pos[n] for k in range(2 * n, size + 1, n)), 0)
    check("n <= 200000: numbers of positive and primitive orders", (sum(pos), len(first)), (5981, 3071))
    check("least orders", first[:4], [2520, 2880, 3150, 3600])
    check("odd orders up to 200000", [n for n in range(1, size, 2) if pos[n]][:3], [121275, 143325, 155925])
    check("even n <= 100000: Table 2 covers exactly the orders outside Table 1", lemmas, 0)


def shapes():
    primes = (3, 5, 7, 11, 13, 17, 19, 23)
    total = wrong = column = up = lemmas = lean = 0
    positive = lean_table()
    sizes = Counter()
    for w in range(10):
        for c in combinations_with_replacement(primes, w):
            for a in range(8):
                f = dict(Counter(c))
                if a:
                    f[2] = a
                t = table(f)
                total += 1
                wrong += t != factorization_test(f)
                lean += positive(f) != {t}
                minimal = t and not any(table(remove(f, p)) for p in f)
                column += minimal != primitive(f)
                if minimal:
                    sizes[a, w] += 1
                if t:
                    up += any(not table({**f, p: f.get(p, 0) + 1}) for p in (2, 3, 5, 7, 29))
                if a:
                    lemmas += t == bool(eliminated(f))
    check("exponent patterns", total, 194480)
    check("patterns: Table 1 and the Lean definition Factors.positive", lean, 0)
    check("patterns: Table 1 and the factorizations", wrong, 0)
    check("patterns: primitive column", column, 0)
    check("patterns: closed under multiplication by a prime", up, 0)
    check("patterns: Table 2 covers exactly the even ones outside Table 1", lemmas, 0)
    check("primitive patterns have a <= 6 and w <= 8", [k for k in sizes if k[0] > 6 or k[1] > 8], [])


# ---------------------------------------------------------------- Table 2
def eliminated(f):
    """Names of the elimination theorems whose hypotheses hold, read off from their Lean statements."""
    a = f.get(2, 0)
    odd = {p: e for p, e in f.items() if p != 2}
    ex = sorted(odd.values(), reverse=True)
    d = len(ex)

    def below(*cap):
        return d <= len(cap) and all(e <= c for e, c in zip(ex, cap))

    apart3 = sorted((e for p, e in odd.items() if p != 3), reverse=True)
    apart = {p: e for p, e in odd.items() if p not in (3, 5)}
    out = []
    if d <= 1:
        out.append("atMostOne")
    if d <= 2 and a <= 3:
        out.append("atMostTwo")
    if below(1, 1):
        out.append("simplePair")
    if a == 1 and odd.get(3) == 1 and odd.get(5) == 1 and len(apart) <= 1:
        out.append("thirty")
    if below(1, 1, 1) and a <= 5:
        out.append("squareThree")
    if below(2, 1, 1) and a <= 1:
        out.append("doubleThree")
    if below(2, 1, 1) and a <= 2:
        out.append("fourDouble")
    if odd.get(3, 0) <= 3 and len(apart3) <= 2 and all(e <= 1 for e in apart3) and a <= 1:
        out.append("familyF")
    if below(1, 1, 1, 1) and a <= 1:
        out.append("squareFour")
    if below(1, 1, 1, 1) and a <= 2:
        out.append("fourSquare")
    if (a <= 3 and odd.get(3, 0) <= 1 and odd.get(5, 0) <= 1 and len(apart) <= 1
            and all(e <= 2 for e in apart.values())):
        out.append("familyE")
    if below(2, 1) and a <= 5:
        out.append("pairFive")
    if odd.get(3, 0) <= 3 and len(apart3) <= 1 and all(e <= 1 for e in apart3) and a <= 4:
        out.append("cubePair")
    return out


# ---------------------------------------------------------------- Table 3
def collision(m, g, u, v, core):
    """The words f_00 and f_10 of Section 4 on n = m*(g*u*v)*k, with the list of the first test."""
    k = core[0] if len(core) == 1 else core[0] * core[1] * core[2]
    n, r = m * g * u * v * k, k // 2
    tooth = (set(range(r)) - {2}) | {r + 2}

    def word(i):
        bits = []
        for z in range(n):
            l, s = z % m, z // m
            if l == 0:
                bit = s % (g * u) < g
            elif l in (1, m - 1):
                bit = (s + i) % (g * v) < g
            elif len(core) == 1:
                bit = s % k in tooth
            elif l in (2, m - 2):
                bit = (s + 1) % (core[0] * core[1]) < core[0]
            else:
                bit = s % (core[0] * core[2]) < core[0]
            bits.append(int(bit))
        return bits

    tail = [2, 2 + m, 2 + (r + 2) * m, 2 + (r + 4) * m] if len(core) == 1 else [2, 2 + m, 3 + m, 3 + 2 * m]
    return n, word(0), word(1), [0, m, 1, 1 + m] + tail


def correlation(X, Y, sign):
    """t -> sum over z of X(t + sign*z) * Y(z), from one product of long integers in base 2^32."""
    n = len(X)
    x, y = bytearray(4 * n), bytearray(4 * n)
    for z in range(n):
        x[4 * z] = X[z]
        y[4 * (-sign * z % n)] = Y[z]
    p = (int.from_bytes(x, "little") * int.from_bytes(y, "little")).to_bytes(8 * n, "little")
    c = [int.from_bytes(p[i:i + 4], "little") for i in range(0, 8 * n, 4)]
    return [c[t] + c[t + n] for t in range(n)]


def mirror_card(X, P):
    n = len(X)
    return sum(all(X[(x + t) % n] for t in P) + all(X[-(x + t) % n] for t in P) for x in range(n))


# m, g, u, v, second core -> order, points, card on X, card on Y, largest overlap with a congruent copy
WORDS = [((4, 3, 3, 5, (14,)), (2520, 777, 5, 6, 732)),
         ((4, 3, 3, 5, (16,)), (2880, 888, 1, 2, 843)),
         ((5, 3, 3, 5, (14,)), (3150, 1092, 11, 12, 1022)),
         ((5, 3, 3, 5, (16,)), (3600, 1248, 7, 8, 1168)),
         ((7, 3, 3, 11, (5, 5, 7)), (121275, 20805, 634, 634 if FORCE else 633, 19755))]


def words():
    for data, want in WORDS:
        n, X, Y, P = collision(*data)
        c, top = Counter(), 0
        for s in (1, -1):
            for A, B, factor in ((X, X, 1), (Y, Y, 1), (X, Y, -2)):
                row = correlation(A, B, s)
                if factor < 0:
                    top = max(top, max(row))
                for value_, times in Counter(row).items():
                    c[value_] += factor * times
        squares = [2 * sum(t * x ** j for x, t in c.items()) for j in range(1, 9)]
        check(f"order {n}: all lists through seven agree and some list of length eight does not",
              (squares[:7], squares[7] > 0), ([0] * 7, True))
        check(f"order {n}: points, cards of {P}, overlap",
              (n, sum(X), mirror_card(X, P), mirror_card(Y, P), top), want)
        check(f"order {n}: the words have equal size and are not congruent", (sum(Y), top < sum(X)), (sum(X), True))


def main():
    tree = ast.walk(ast.parse(Path(__file__).read_text("utf-8")))
    ops = sum(isinstance(x, ast.Div) or isinstance(x, ast.Constant) and type(x.value).__name__ in ("fl" + "oat", "complex")
              or isinstance(x, ast.Name) and x.id in ("fl" + "oat", "complex") for x in tree)
    check("FloatOps", ops, 0)
    source()
    sieve()
    shapes()
    words()
    print(f"FloatOps={ops} BAD={BAD} EXIT={int(BAD > 0)}")
    return int(BAD > 0)


if __name__ == "__main__":
    sys.exit(main())
