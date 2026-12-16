# Batch 037 · Directional limits and disjoint pairs

16 December 2026 · [Previous](../036/README.md) · [Queue](../state.json) · [Submission register through 034](../034/Review.md)

Five partial results. The two source blobs match the frozen inventory. The first three notes use the [transfer audit](../036/Transfer.md). The last two use distinct promise classes and share a [conditional Lean reduction](Pair37.md). Neither complexity conjecture is settled. No separation of P and NP is claimed.

| ID | Progress | Exact test | Submission decision on 16 December |
|---|---|---|---|
| [232](232.md) | Five-dimensional variation criterion for the six-dimensional problem | [Line crossings](variation.py) | [9379](https://github.com/google-deepmind/formal-conjectures/pull/9379) discusses the endpoint claim. The line variation bound is missing. |
| [233](233.md) | Nodal area test for a transverse limit | [Lattice tubes](nodal.py) | Same third-party PR. No unrestricted area estimate. |
| [234](234.md) | Mean jump and potential test in dimension eight | [Translated fronts](jump.py) | The same PR records the [OpenAI claim](https://github.com/openai/math/tree/main/preprints/De-Giorgis-conjecture-in-dimension-eight-September-26-2026). No independent verification of the full manuscript. |
| [235](235.md) | Error amplification by nested majorities | [Votes and padding](npairs.py) | [5541](https://github.com/google-deepmind/formal-conjectures/pull/5541) states the problem. An equivalent large-error condition is unproved. |
| [236](236.md) | Binary covers and the exact boundary of a restricted query method | [Decision trees](copairs.py) | Same statement PR. The obstruction does not cover general polynomial reductions. |

No new solution or bibliographic submission qualified for either upstream. AItoBit's previous reference-only [PR 10663](https://github.com/google-deepmind/formal-conjectures/pull/10663) for 227 passed the [Lean build](https://github.com/google-deepmind/formal-conjectures/actions/runs/49717588645) and was marked ready. This does not certify the cited paper.

Run `lake build`, `lake env lean batches/037/Pair37.lean`, `sh batches/037/replay.sh` and `python3 check_index.py` from the root. See [axiom lists](../../checks/Pair37.json) and [finite output](../../checks/finite037.log). The combined log incorporates separately executed replays. Next IDs are 237–241.
