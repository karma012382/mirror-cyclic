# Version 1.0.0 · 2026-12-30

Kangsu Kim · KΛRMA Research · ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · [KARMA082@proton.me](mailto:KARMA082@proton.me)

First public release, a preprint without peer review. MIT license. DOI [10.5281/zenodo.25771350](https://doi.org/10.5281/zenodo.25771350)

**Result.** The mirror deck of a binary word on a cycle of length n adds the counts of each pattern in the word and in its reflection. Patterns of eight points always determine the word up to rotation and reflection. Seven points suffice exactly outside the orders in Table 1 of the paper. The smallest orders that need eight points are 2520, 2880, 3150 and 3600, and the smallest odd one is 121275.

**Lean.** The theorem `Classification.allNatural` proves the classification for every n at least one with Lean 4.37.1 and Mathlib. It covers odd and even orders, the construction of the collisions and the upper bound. The proof uses the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The package has 217 modules with 23444 lines.

**Integer checks.** The program `verify.py` checks the equivalent factorizations, the primitive orders and the list of smallest orders, which are outside the Lean theorem. It also constructs five collisions explicitly. The control run with `--force-fail` returns 1 by design.

**Contents.** The paper in PDF, TeX and Markdown, the Lean sources with pinned dependencies, `verify.py`, `replay_lean.py`, citation metadata and checksums.

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.
