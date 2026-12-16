# Batch 031 · Quantum problems and Beaver recurrences

16 December 2026 · [Previous](../030/README.md) · [Queue](../state.json)

| ID | Partial progress | Exact computation |
|---|---|---|
| [201](201.md) | An explicit finite decision threshold for a given AME pair. General classification still missing | [Small dyadic tests](grid.py) |
| [202](202.md) | Separability for PPT compositions factoring through an intermediate spin projection | [Filtered maps](maps.py) |
| [203](203.md) | Refined BMV lower bound when one input has at most two eigenvalues, and a sufficient condition for signed groups | [Rational word averages](bmv.py) |
| [204](204.md) | No semilinear inductive invariant on the two counters can certify diagonal avoidance | [Orbit and modular lifts](beaver.py) |
| [205](205.md) | Obstruction to context-free invariants on synchronized digits in odd bases | [Pumping and exact orbit](hydra.py) |

All four source files matched the pinned copies. The five questions remain unresolved here. See [AME](https://github.com/google-deepmind/formal-conjectures/pull/3491), [PPT](https://github.com/google-deepmind/formal-conjectures/pull/8552), [BMV](https://github.com/google-deepmind/formal-conjectures/pull/9355) and [Beaver Math Olympiad](https://github.com/google-deepmind/formal-conjectures/pull/251). [PR 6765](https://github.com/google-deepmind/formal-conjectures/pull/6765) concerns different recurrences. No upstream submission.

The [ten auxiliary Lean checks](Parity31.md) cover the score and parity lifting, including exact transfer of the indexed recurrences. The start in the negative extension theorem can differ from eight. See [axiom lists](../../checks/Parity31.json) and [finite output](../../checks/finite031.log). Run `lake build`, `lake env lean batches/031/Parity31.lean`, `sh batches/031/replay.sh` and `python3 check_index.py` from the root. The map test uses SymPy 1.14.0. The combined log incorporates separately executed replays.

Next IDs are 206, 207, 208, 210 and 211. ID 209 already has a separate verified countermodel.
