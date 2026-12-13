# Young diagram reconstruction · MO444983

**v0.1.0 · 2026-12-14 · Partial results for review. General uniqueness remains unresolved here.**

Can the number of extensions of a fixed standard Young tableau, observed at every length, recover its shape up to transposition? This repository records a proposed reduction to at most two candidates, tests for excluding the second candidate, and formal proofs of selected lemmas.

**研究記録** [統合証明書](CERTIFICATE.md) ｜ [先行研究と新規性の範囲](PRIOR_ART.md) ｜ [再現手順](REPRODUCE.md) ｜ [初版の内容](CHANGELOG.md)

| Question | Location |
|---|---|
| Why can two even cycles hide the first discrepancy? | [Character calculations](notes/Characters.md) |
| How many normalized terminal observations suffice for a two-element list? | [Recovery and asymptotic bound](notes/Recovery.md) |
| What further constraints do repeated endpoints impose? | [Endpoint bounds and parity test](notes/Endpoints.md) |
| Why can any fixed number of observations at both ends fail? | [Construction](notes/FixedWidth.md) |
| Which parts were checked by Lean? | [Lean files](lean) · [Axiom reports](checks/lean.log) |

The short window concerns normalized counts near the **end of the deletion sequence** with known area. It does not give the same bound for a prefix of extension counts. The mathematical notes are in Japanese. Python uses exact arithmetic. The six Lean files verify selected implications and do not constitute a formal proof of the MathOverflow conjecture.

Research lead and repository maintainer: [@qtyan0721](https://github.com/qtyan0721). The maintainer chose the research direction, coordinated independent explorations, and requested cross-checking and publication. AI assistance included OpenAI GPT-6.2 Sol for exploration and ChatGPT/Codex for derivations, checks, synthesis and implementation. The maintainer has not been represented as independently verifying every proof. No external endorsement or priority claim is implied.

Original question: [MathOverflow 444983](https://mathoverflow.net/questions/444983/does-counting-extensions-of-standard-young-tableaux-determine-its-shape). [Left to Solve](https://lefttosolve.com/p/mo-444983).
