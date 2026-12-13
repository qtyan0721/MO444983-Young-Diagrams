# Reproduction · v0.1.0

## Python

Run from this directory with Python 3.12.16 and SymPy 1.14.0. No network access is required after installation.

```bash
python -m pip install -r requirements.txt
python check.py
```

The runner compares output against the six Python logs in checks/. Leave assertions enabled. For a quick independent check of the 21 hard inputs run `python code/involution_test.py`. The full suite may take several minutes.

| Script | Check |
|---|---|
| demo.py | Direct corner-removal recursion versus reconstruction for each transpose representative at areas 1 through 25 |
| pf.py | Exact comparisons with the expanded observation polynomial through degree 14 and four diagram examples |
| extra.py | Numerical rational checks of the two-stage coefficients at 15 pairs of indices and 35 selected endpoint reconstructions |
| localize.py | Four safe-degree localization examples and one invertible moment matrix example with trial degree |
| involution_test.py | Fixed sample of 21 partitions, preservation of 18 observations, double reflection on determined coordinates and failure of integer tests |
| escape.py | Symbolic checks for one staircase family at fixed orders |

The sample was selected in an earlier character-coordinate search. It is included as explicit integer partitions. Replaying the sample does not reproduce or certify an exhaustive search through area 100. The computational tests do not establish the universal statements.

## Lean

Use a Lake project containing Lean 4.33.1 and mathlib4 v4.33.1, revision `0df444a360eaa60ab8c11dca51a86af692955474`. From that project run `bash /absolute/path/to/this/repository/check-lean.sh`. The script compiles the six standalone files with implicit variable creation disabled. See [the checked declarations](checks/lean.log).

| File | What is formalized |
|---|---|
| First.lean | First differing products under explicit support and sign hypotheses |
| TwoSteps.lean | Algebraic elimination after the combinatorial coefficients have been supplied |
| Fiber.lean | Consequences of the pairwise sum, a distinguishing bit and a conditional divisibility step |
| MomentRecovery.lean | Newton identities and reconstruction of signed finite multisets |
| SquareBound.lean | Arithmetic of the square comparison and support-size estimate under tail hypotheses |
| Saturation.lean | Cross-root substitution, parity sum, coefficient cancellation and the area inequality under stated hypotheses |

No custom axioms or proof placeholders are used. The printed dependencies are subsets of propext, Classical.choice and Quot.sound. The character counts, formal-series identities, degree argument for saturation, localization and the full connection to Young diagrams are not all formalized. No official check of a proof of the original conjecture has been performed.

## Integrity

Run `sha256sum -c SHA256SUMS` in the release directory. The manifest covers the published files other than itself. Use the tag and commit together for citations.
