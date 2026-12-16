# Batch 029 · Triple phases and absolutely maximally entangled states

16 December 2026 · [Previous](../028/README.md) · [Queue](../state.json)

| ID | Result | Exact checks |
|---|---|---|
| [191](191.md) | External SIC existence proof, independent multiplicity bound in arbitrary dimension | [Two moments](atoms.py) |
| [192](192.md) | At least 512 occupied entries for AME(8,4), with 513 excluded | [Polynomial and packing](four.py) |
| [193](193.md) | At least 1584 for AME(8,6), excluding a binary times ternary factorization | [Profiles and purities](six.py) |
| [194](194.md) | At least six Schmidt terms for AME(8,10) across the prime layers, obstruction to shifts with distinct differences | [Rank lists and cuts](ten.py) |
| [195](195.md) | At least 9504 occupied entries for AME(10,6), obstruction to a four-term graph purification | [Shadow and stabilizers](deca.py) |

The two upstream files matched their pinned copies. The [SIC proposal](https://github.com/google-deepmind/formal-conjectures/pull/7600) already exists. The external proof was not rebuilt here. For AME see [the original formalization](https://github.com/google-deepmind/formal-conjectures/pull/3491), [related constructions](https://github.com/google-deepmind/formal-conjectures/pull/5561) and [the seven-qubit obstruction](https://github.com/google-deepmind/formal-conjectures/pull/7586). The four AME answers remain partial. No upstream submission.

The [common support argument](Cuts29.md) proves a discrete decision-tree estimate in Lean, then strengthens it by written arguments and [exact arithmetic](gap.py). Run `lake build`, `lake env lean batches/029/Cuts29.lean`, `sh batches/029/replay.sh` and `python3 check_index.py` from the root. See [four axiom checks](../../checks/Cuts29.json) and [replay output](../../checks/finite029.log). The combined log incorporates separately executed replays.

Next IDs are 196–200.
