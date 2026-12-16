# Verification guide

Research snapshot of 17 December 2026. [Paper](paper/YoungDiagrams.pdf) · [Results and corrections in Japanese](Results_JA.md) · [Independent script](checks/independent.py) · [Computational supplement](checks/Computations.zip)

## What the original question measures

We checked [the full original question](https://mathoverflow.net/questions/444983/does-counting-extensions-of-standard-young-tableaux-determine-its-shape) against [the Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-444983.lean). A chain starts at the given shape. Each inclusion adds one cell, uniquely labelled by its step number plus the original area. Conversely the successively labelled cells give exactly this chain. At zero steps there is just one constant chain, including for the empty diagram. The two input areas are not assumed equal. The target asks for equality or transpose under equality of all extension counts. The window bound in the paper needs known area and normalized downward data. Equation (1) supplies both from full extension data.

The [published target](https://lefttosolve.com/p/mo-444983) remains unresolved in this research. None of the files in this snapshot is offered as an OMA solution. No proof lease or new solution PR was used to publish this archive.

## Quick verification

In a clean checkout with Python 3.12, keep assertions enabled.

```bash
sha256sum -c SHA256SUMS
python3 synthesis/checks/verify.py
python3 check.py
```

The last command uses SymPy 1.14.0 and replays the six [original regression checks](../REPRODUCE.md). All six passed against their recorded outputs. The first two commands need only core utilities and the Python standard library. The verifier checks the integrity manifest and the extracted Lean log, then reruns the two programs below. Log checks do not execute Lean.

- [independent.py](checks/independent.py) uses downward recursion, hook products, the one-cycle Frobenius formula and selected direct upward and endpoint counts. [Output](checks/independent.log). At each fixed area from 0 through 42, the full normalized window in Theorem 1 separated all transpose orbits. The 2,236 two-row tests concern the two successive observations at a hidden pair of lengths 2 and 4. They are not a count of full collisions.
- [reciprocal.py](checks/reciprocal.py) checks the power cancellations, gap and sign conditions at even indices 4, 6 and 8. At 4 it constructs the entire signed endpoint list and cross-multiplies dimension factors. [Output](checks/reciprocal.log). It does not enumerate deletion chains on the very large constructed diagrams. Section 6 of the paper proves the general statement.

## Lean 4 replay

We used Lean 4.33.1 and [Mathlib v4.33.1 at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The [successful CI job](https://github.com/qtyan0721/MO444983-Young-Diagrams/actions/runs/49833672915/job/153548167287) was run on [731d7ef](https://github.com/qtyan0721/MO444983-Young-Diagrams/commit/731d7efcbf9ae2eb1a238eedac04abf589655b5a). That revision contains the same Lean sources used here. See [the workflow](../.github/workflows/mo444983-replay.yml) and [extracted log](checks/replay.log). The extraction retains the version, each compilation, the dependency reports and each replay line. Timestamps and runner diagnostics are omitted.

The run compiled and replayed 37 modules with leanchecker. The 164 distinct declarations printed by `#print axioms` break down as follows.

| Dependencies | Count |
|---|---:|
| None | 1 |
| propext | 7 |
| propext, Quot.sound | 42 |
| propext, Classical.choice, Quot.sound | 114 |

No proof placeholders, new axioms, unsafe declarations or native_decide occur in the selected sources. A dependency report for a lemma does not certify the mathematical hypotheses used to invoke it. Some modules have internal lemmas. The number 164 counts printed names only.

To run again, in a Mathlib checkout at the stated revision with the Lean toolchain and Mathlib cache available, invoke the following, substituting the absolute checkout location for REPO.

```bash
bash "$REPO/synthesis/formal/replay.sh"
```

The script compiles in a temporary directory. The environment must supply leanchecker. It uses the [six original sources](../lean) and [31 additional Lean sources](formal/), including two new modules for this synthesis.

| Result | Lean coverage | Mathematical input outside these files |
|---|---|---|
| [Observation](formal/Observation.lean) | Prefix equivalence for the binomial transform with constant coefficient one, recovery of the last positive index and dimension under support hypotheses, first-gap algebra | Young lattice commutator, positive terminal count, character formula |
| [First](../lean/First.lean), [TwoSteps](../lean/TwoSteps.lean), [Fiber](../lean/Fiber.lean), [WindowFiber](formal/WindowFiber.lean) | Minimum support implications for lists, elimination of supplied coefficients, adjacency, cardinality bound, bit test, extra endpoint separation | Class sums, square-root counts, the loss-two enumeration and production of witnesses for actual diagrams |
| [MomentRecovery](../lean/MomentRecovery.lean), [SquareBound](../lean/SquareBound.lean), [Saturation](../lean/Saturation.lean) | Newton recovery and conditional support, cross-root and area estimates | Translation to signed endpoint sets, extremal geometry |
| CoreSeven, LimitSeven, Signs | Padé uniqueness, divisibility and numerical contradiction under listed hypotheses | Analytic bounds, finite-field enumeration |
| Tower, Hankel | Selected coefficient recurrence, lattice and moment constraints | Full realization theorem |
| TwoDirections, EmptyMoment, Valuation, Rank | Algebra in two directions, integer right-inverse certificate, resonance and rank lemmas | Derivation of the coefficient matrices |
| Centers, Gaps, Exact, Dyadic | Separation algebra and witnesses | Uniform approximation estimates |
| Stair, Contrast, ModThree, Audit | Arithmetic of staircase parameters and report collection | Interpolation, inequalities and finite residual cases |
| Local, Lift, Filter, Band, Higher, Sharp, Charge | Local algebra, interpolation consequences and arithmetic obstructions | Exhaustiveness of the six-corner sieve, general endpoint identities and charge minimization |
| BesselLine, Border, Variance, Poles, Cubic | Selected contact and quotient inequalities, moments and extremal tests | Full transfer from deletion counts to quotient information and reconstruction |

## Recomputing the accompanying partial results

Extract [Computations.zip](checks/Computations.zip) into a fresh directory. Read its README. Run `sha256sum -c SHA256SUMS` in Computations before executing any scripts there. The archive contains only the selected computational studies. The 27 mathematical notes preserve their own notation and original working filenames. Some mention ancillary files from earlier snapshots. The table above and the extracted run.sh specify exactly what is included and rerun in this edition.

```bash
bash run.sh
# For the additional C++ enumerations use a separate clean extraction.
bash run.sh full
```

The shorter run checks supplied outputs for the costly enumerations. The full option reruns the specified searches. Keep Python assertions and C++ assertions on. The environment used here was Linux x86-64 with AVX-512, GNU C++17, OpenMP, Python 3.12.16, NumPy 2.3.5 and SymPy 1.14.0. Parallel record order is immaterial. We ran the short script on a fresh extraction. For the large searches, we also launched the full runs separately from their study directories. To compare nine regenerated outputs after a full run, set REPO to the absolute path to this checkout. From the extracted Computations directory, run

```bash
python3 "$REPO/synthesis/checks/compare.py" Seven_Pade T05_Six_SevenLift
```

[Comparison output](checks/compare.log) records SHA-256, row count and path for each file. The script sorts the rows as byte strings and normalizes line endings to LF. It checks equality with the records in the original ZIP, preserving duplicate rows. Use fresh outputs for this check. Running it on unmodified supplied logs is only an integrity check.

| Study | Evidence inspected in this edition |
|---|---|
| Combined Durfee size seven | Recomputed the small zero-content cases and the residue searches at 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61 and the larger moduli 67 and 73 for the 3-versus-4 case. The three sorted residue logs agreed with the supplied records. The divisibility products including 360 are 201065796616126235971320 for 2 versus 5 and 5813747384022000320040 for 3 versus 4. For 3 versus 4, 47, 59 and 61 each leave one residue and are excluded from the product. |
| Up to six removable corners | See the corrected [six-corner note](notes/T05_Six.md). The denominator in the doubly singular branch uses the square of the reduced even denominator. We reran the full C++ enumeration with four OpenMP workers. All 406, 435, 2,175 and 435 rows of first, rare, lowB and highB respectively agreed after sorting. The exact table test passed for 18,460 diagrams. The total of 48,995,565,068 counts oriented finite-field laws, not integer diagram pairs. |
| T01 and T02 | Recomputed the integral right inverse, 390 interpolation entries on 508 small diagrams, fixed-index comparisons, 7,984 rank checks, and two ways of narrowing 44,726 residue multisets down to two. |
| T03 and T04 | Rechecked walk identities, dyadic and sign calculations, coefficient elimination and the staircase residual loop over 118,704 parameter choices. |
| T05 | Replayed endpoint, congruence, hook, exchange and charge checks. Regenerated the five-slot outputs in Rooted and verified both cases. The 29-adic family fails at the next row. |
| T06 and T07 | Replayed both signs of the triangular check through half-width 256, the small local checks, and the SelfCore, DividedLayers, PostContact and UnrestrictedPositions programs. The six-cell obstruction to naive local reconstruction is retained. |
| Fixed order | Regenerated examples at 9, 10 and 14 and verified the supplied rank-22 interpolation sample with certificate.py. We did not regenerate the large input sample. |

The supplementary computations support the individual notes. Rerunning a program cannot exclude a common error in its model or in the proof of coverage. These computations and the general paper proofs have not received independent external peer review.
