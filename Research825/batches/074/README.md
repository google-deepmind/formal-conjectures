# Batch 074 · Local IDs 420–424

20 December 2026 · [Prior review](../073/README.md) · [Results](../../RESULTS.md)

A lift obstruction, a conditional exponent bound, two counting criteria and a square-divisor test. All five targets remain open here.

| ID | Evidence | Submission decision |
|---|---|---|
| [420](420.md) | One surviving lift per permitted residue and 5976 pairs tested. | Composite and prime norm cases remain on the surviving lifts. · [Related PR #625](https://github.com/google-deepmind/formal-conjectures/pull/625) |
| [421](421.md) | Conditional exponent bound and 29 proper divisor checks. | Bound assumes compositeness. · [Related PR #141](https://github.com/google-deepmind/formal-conjectures/pull/141) |
| [422](422.md) | Totient count divided by 2ⁿ characterizes prime infinitude via unboundedness. | No asymptotic lower bound. · [Related PR #141](https://github.com/google-deepmind/formal-conjectures/pull/141) |
| [423](423.md) | Normalized totient count tends to zero exactly for infinitely many composites. | A prime tail remains possible. · [Related PR #141](https://github.com/google-deepmind/formal-conjectures/pull/141) |
| [424](424.md) | No prime square witness with prime up to two million at any index. | Larger primes remain unrestricted by the scan. · [Related PR #5735](https://github.com/google-deepmind/formal-conjectures/pull/5735) |

[FermatLinks.lean](FermatLinks.lean) passed [CI run 50616865421](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50616865421) with warnings as errors. Each of partition (422 or 423), tail (421 implies both the negation of 422 and 423) and unique_index (424 witness uniqueness for a fixed divisor) reports only propext, Classical.choice and Quot.sound. These proofs import Mathlib directly and use none of the conjectures as theorems. The order and counting arguments remain on paper.

Upstream searches for Feit and Thompson, Fermat numbers and fermatNumber include rbsmith-google's #625 and Reklle's #141 for the statements, and smmercuri's #5735 for the corrected squarefree question. AItoBit's [#10201](https://github.com/google-deepmind/formal-conjectures/pull/10201) concerns Catalan–Mersenne. No corresponding openai/math PR surfaced. See the [earlier audit](earlier.md), including 24 pre-batch decisions, four recent targets and a [replay of seryn33’s graph](687.py). [Header checks](headers.log) use [source_check.py](source_check.py) with the pinned 91804c04e56b45f7b1a8c398737b9df77a3118d8 and live ecc6eb8fff91580c0a16ad135adae1d1323b2c35 checkout roots in that order. These check statement fidelity only. Research and code assisted by OpenAI ChatGPT.

[Replay](replay.sh) from this directory with Python 3 and assertions enabled. [Recorded output](../../checks/finite074.log). See the scope of the checks above. No locally verified complete upstream proof or independent openai/math contribution. Searches include drafts and closed PRs. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
