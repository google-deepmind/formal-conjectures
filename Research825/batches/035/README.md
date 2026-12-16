# Batch 035 · Packing, burning, cardinality, derivatives and Catch-Up

16 December 2026 · [Previous](../034/README.md) · [Queue](../state.json) · [Earlier review by ID](../034/Review.md)

Five partial results. The source blobs matched the frozen index. AItoBit opened [PR 10662](https://github.com/google-deepmind/formal-conjectures/pull/10662) for the references in 222 and 225. This changes only the two module docstrings. Both questions retain their open tags. None of the five has a complete verified solution here for either upstream. The openai/math searches by topic did not identify a matching submission.

| Local ID | Written progress | Replay | Submission decision on 16 December |
|---|---|---|---|
| [222](222.md) | Weighted criterion for prescribed partitions | [Permutations](packing.py) | 10662 cites bounded-degree and asymptotic results. [7995](https://github.com/google-deepmind/formal-conjectures/pull/7995) is a different sufficient condition. No argument for arbitrary partitions. |
| [223](223.md) | Restrictions after any leaf deletion | [Rooted trees](burning.py) | [8429](https://github.com/google-deepmind/formal-conjectures/pull/8429) and [8813](https://github.com/google-deepmind/formal-conjectures/pull/8813) concern paths. The cited large-order result still leaves a finite range and was not independently rebuilt. |
| [224](224.md) | Necessary sequence of large zero sets | [Private zeros](lindelof.py) | [5740](https://github.com/google-deepmind/formal-conjectures/pull/5740) corrected the separation hypothesis. Known conditional constructions do not give the requested unconditional witness. |
| [225](225.md) | Four-term exclusion in degree 24 | [Modular resultants](casas.py) | 10662 corrects the conditional citation. [8802](https://github.com/google-deepmind/formal-conjectures/pull/8802) and [10230](https://github.com/google-deepmind/formal-conjectures/pull/10230) concern special cases. Arbitrary support remains. |
| [226](226.md) | Paired reply, deficit bands and [eight Lean checks](Game35.md) | [All subsets through 17](catchup.py) | [9277](https://github.com/google-deepmind/formal-conjectures/pull/9277) covers two replies. The small-deficit argument is incomplete. |

Run `lake build`, `lake env lean batches/035/Game35.lean`, `sh batches/035/replay.sh` and `python3 check_index.py` from the root. See [axioms](../../checks/Game35.json) and [finite output](../../checks/finite035.log). The combined log incorporates separately executed replays. Next IDs are 227–231.
