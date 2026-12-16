# Batch 030 · Five tests for absolutely maximally entangled states

16 December 2026 · [Previous](../029/README.md) · [Queue](../state.json)

| ID | Parameters | Partial result | Exact reproduction |
|---|---|---|---|
| [196](196.md) | 10,10 | A repeated-difference probability of at least 3/448 in any quinary AME graph basis | [Swap and graph tests](swap.py) |
| [197](197.md) | 11,3 | At least 746 occupied words using Golay uniqueness, including exclusion of arbitrary phases at 729 | [Polynomial ranks](trits.py) and [full difference ranks](lift.py) |
| [198](198.md) | 11,6 | Binary marginal purity at most one half, and a ternary decoupling obstruction | [Exact linear identities](middle.py) |
| [199](199.md) | 12,6 | Exclusion of dyadic probabilities in a binary-controlled Weyl construction | [Circulants and phase bins](twelve.py) |
| [200](200.md) | 12,10 | Layer rank at least 13, with an obstruction for an enlarged parabola of shift labels | [Clique search](large.py) |

All five [indexed](../../catalog/OpenQuantumProblems/README.md) existence problems remain unresolved here. The current module matched the pinned copy. [PR 3491](https://github.com/google-deepmind/formal-conjectures/pull/3491) gives the underlying formulation and [PR 5561](https://github.com/google-deepmind/formal-conjectures/pull/5561) addresses different parameters. No upstream submission.

The [product bounds](Weights30.md) include [six local Lean certificates](../../checks/Weights30.json) for the arithmetic behind four of the five cases. The Golay argument is written mathematics with finite computation and an external classification input. Run `lake build`, `lake env lean batches/030/Weights30.lean`, `sh batches/030/replay.sh` and `python3 check_index.py` from the root. See [replay output](../../checks/finite030.log). The combined log incorporates separately executed replays.

Next IDs are 201–205.
