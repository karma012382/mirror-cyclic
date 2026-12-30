# When do cyclic mirror decks require eight points?

Kangsu Kim · KΛRMA Research · ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · [KARMA082@proton.me](mailto:KARMA082@proton.me)

Version 1.0.0 · 2026-12-30 · Preprint, not peer reviewed · MIT

DOI [10.5281/zenodo.25771350](https://doi.org/10.5281/zenodo.25771350)

Take a cyclic word of zeros and ones. For each pattern of positions, count its occurrences in the word and in the reversed word, and keep only the sum. Patterns of eight points always determine the word up to rotation and reflection. Seven points are enough unless the length has a factorization of a certain kind. This package determines all these lengths. The smallest are 2520, 2880, 3150 and 3600, and the smallest odd one is 121275.

Read the [paper](MANUSCRIPT.pdf), its [Markdown edition](MANUSCRIPT.md) or the [TeX source](MANUSCRIPT.tex). Table 1 of the paper gives the full list in terms of the factorization of n.

## The theorem

The classification is proved in Lean 4 for every n at least one. The final statement is in [MirrorCyclic/Classification/Complete.lean](MirrorCyclic/Classification/Complete.lean).

```lean
theorem allNatural : ∀ n : ℕ, 1≤n →
    (Construction.PosTable1 n ↔ Construction.Mirror7 n) ∧
    (Construction.PosTable1 n ↔ FourierDeck.Mirror7Collision n) ∧
    (Construction.Reconstructs n 7 ↔ ¬Construction.PosTable1 n) ∧ Construction.Reconstructs n 8
```

`PosTable1 n` says that n is in Table 1. `Mirror7 n` says that two noncongruent words of length n agree on all patterns of at most seven points and differ on some pattern of eight points. `Mirror7Collision n` is the same without the pattern of eight points. `Reconstructs n k` says that patterns of at most k points determine the word. Section 7 of the paper explains all definitions.

The proof uses the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The table itself is part of the theorem. Its equivalent form by two factorization tests, the column of primitive orders and the list of the smallest orders are checked by exact integer computation in `verify.py`.

## Build the proof

You need [elan](https://github.com/leanprover/elan) and Git. The toolchain is Lean 4.37.1, and [lake-manifest.json](lake-manifest.json) pins Mathlib at commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies.

```sh
lake exe cache get
lake build
```

The first command downloads the compiled Mathlib. The second one compiles the 217 modules of this package. Most of them depend on each other in a chain, so the build runs largely in sequence. To see the axioms, save the following lines as `Axioms.lean` and run `lake env lean Axioms.lean`.

```lean
import MirrorCyclic.Classification.Complete
#print axioms Classification.allNatural
```

## Check the proof independently

After the build, the next command exports the proof and checks it with two kernels. One is the Lean kernel through `leanchecker`, the other is the separate implementation `nanoda`. Both tools come with the Lean toolchain.

```sh
python -I -B -X utf8 replay_lean.py
```

The script also runs controls that must be rejected, among them a wrong proof of the main theorem. For the declarations of `Classification` it reports 38770 checked declarations. These are the 38159 constants reached by the proof and 611 recursors that the exporter adds with inductive types. With the option `--all` a second pass covers every declaration of the 217 modules. It takes much longer, because the kernels then also evaluate explicit collisions that the main theorem does not need.

## Check the integer statements

```sh
sha256sum -c SHA256SUMS.txt
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
```

Python 3.10 or later is enough, and no other package is needed. The second command returns 0. The third one changes a single expected value and returns 1. The program

- compares Table 1 with the two factorization tests and with the primitive orders for all n up to 200000 and for 194480 exponent patterns, which together with Section 2 of the paper covers every n
- reads the Lean definition of the table from the source and compares it with Table 1 on the same patterns
- confirms that the elimination theorems of Table 2 cover exactly the even orders outside Table 1, for all even n up to 100000 and for the even patterns
- builds the collisions at the orders 2520, 2880, 3150, 3600 and 121275 and verifies all patterns of at most eight points through an exact identity
- checks that the Lean tree is complete and that the paper quotes its definitions correctly.

It uses integers only and takes less than a minute.

## Guide to the Lean files

All modules are in the folder `MirrorCyclic`. Each folder uses the namespace of the same name.

| Folder | Modules | Content |
|---|---|---|
| `Classification` | 141 | Directed four-deck theorem, exchange relation, all even orders, final theorem |
| `FourierDeck` | 29 | Fourier transform of words, the odd orders |
| `Construction` | 16 | Definition of the decks and of Table 1, construction of the collisions |
| `Witness2880`, `Witness20580`, `Witness121275` | 13 | Explicit collisions and row lemmas used in the general proofs |
| `AnchoredDeck`, `CyclePair`, `DeckFiber`, `PhaseDistance`, `PhaseRow` | 10 | Counting on product cycles, short lists and short rows |
| `BinaryGroup`, `Elementary`, `FiniteGeometry` | 8 | A general library for finite sums, natural numbers, small finite fields and bounded search |

Good starting points are `Classification.directed4` in `Prime`, `Classification.gate` and `Classification.reconstruct8` in `Gate`, `Classification.Exchange.separate` in `Exchange`, `FourierDeck.odd_complete` in `Direct` and `Construction.table1_implies_mirror7_collision` in `Arithmetic`.

## Rebuild the paper

The PDF was made with pdfTeX. With the following settings the build is reproducible byte for byte on the same TeX installation.

```sh
export SOURCE_DATE_EPOCH=1798588800 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3; do pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error MANUSCRIPT.tex; done
```

## Citation, license and disclosure

Please cite the DOI [10.5281/zenodo.25771350](https://doi.org/10.5281/zenodo.25771350). The file [CITATION.cff](CITATION.cff) has the full metadata. The code and the paper are released under the [MIT License](LICENSE).

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.
