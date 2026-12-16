# Young diagram reconstruction from tableau extension counts

**Research snapshot v0.2.0 · 17 December 2026 · Partial results, open for review**

[Read the paper](synthesis/paper/YoungDiagrams.pdf) · [LaTeX](synthesis/paper/YoungDiagrams.tex) · [日本語総括・訂正](synthesis/Results_JA.md) · [Verification](synthesis/VERIFICATION.md) · [Lean](synthesis/formal/) · [Computations](synthesis/checks/Computations.zip)

The [MathOverflow question](https://mathoverflow.net/questions/444983/does-counting-extensions-of-standard-young-tableaux-determine-its-shape) asks whether the numbers of extensions of a fixed standard Young tableau at all lengths recover the shape up to transposition. Our paper gives an upper bound of **two transpose orbits**. We do not know whether two distinct orbits can survive all the counts.

## Results in the preprint

- For known area $n$, the normalized terminal deletion data through index $4\lfloor\sqrt{n/2}\rfloor$, capped at $n$, suffice for the two-orbit bound. A self-conjugate shape is unique. The extension sequence determines the area and the deletion sequence by a triangular transformation.
- The remaining discrepancy must start with adjacent even cycle lengths. A single extra endpoint statistic separates the two candidates. This statistic goes beyond the totals in the original question.
- For any prescribed initial length and any odd $s\ge 7$, there are equal-area, equal-dimension non-transpose pairs whose initial deletion counts agree and whose first normalized terminal discrepancy is exactly at $s$.

These arguments are independent of the computation-assisted small-parameter results in the [27 research notes](synthesis/notes/). The [corrected six-corner analysis](synthesis/notes/T05_Six.md) supersedes the old five-corner enumeration. The earlier counts obtained using a single copy of a repeated denominator are withdrawn. For combined Durfee size seven, read [the size bound](synthesis/notes/Total7.md) and [the finite-field exclusion](synthesis/notes/Seven_Pade.md) together.

## Verification and scope

The [pinned Lean replay](https://github.com/qtyan0721/MO444983-Young-Diagrams/actions/runs/49833672915) compiled and replayed 37 modules and reported the axiom dependencies of 164 declarations, using at most the three standard axioms. These formal results concern selected steps. In particular, the class-algebra enumeration and the translation from diagrams to the hypotheses of the fibre lemmas remain paper arguments. No complete Lean proof of the conjecture or of the main paper theorems is claimed.

Run `python3 synthesis/checks/verify.py` from this snapshot for the integrity and independent example checks. Read [the verification guide](synthesis/VERIFICATION.md) for full instructions, coverage, and limits. The [initial snapshot](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/eb0ac28ebce0599deb5483fcdf0457aa33344bd2) includes the original [certificate](CERTIFICATE.md), [literature notes](PRIOR_ART.md), [reconstruction](notes/Recovery.md), [fixed-width construction](notes/FixedWidth.md), [checks](REPRODUCE.md) and [six Lean sources](lean/).

## Attribution and citation

Research direction and maintenance by [@qtyan0721](https://github.com/qtyan0721). OpenAI models (including GPT-6.2 Sol for exploration and ChatGPT/Codex for derivation, checks, code and synthesis) assisted with this project. The maintainer is not represented as independently certifying each proof. The manuscript is a public, unrefereed preprint. We claim no external endorsement, priority or settlement of [Left to Solve mo-444983](https://lefttosolve.com/p/mo-444983).

Suggested citation — MO444983 project (@qtyan0721), *Two candidates for a Young diagram from extension counts*, research snapshot v0.2.0, 17 December 2026. Include the Git commit of the version used.
