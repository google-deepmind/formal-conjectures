# Batch 022 · Green 78, 82, 84, 86 and 87

16 December 2026 · [Previous](../021/README.md) · [Queue](../state.json)

| ID | Scope | Experiment |
|---|---|---|
| [112](112.md) | Partial. Sharp doubling under a rotation fibre hypothesis | [Bands](rotation.py) |
| [113](113.md) | Partial. Exact minima through ten and at twelve | [Sturm chains](zeros.py) |
| [114](114.md) | External affirmative answer by OpenAI. Conditional paired sign construction | [Circle certificates](flat.py) |
| [115](115.md) | Partial. Uniform polylogarithmic load at fixed binary weight | [Arc minima](interval.py) |
| [116](116.md) | Partial. Prime-power non-equality and an adjacent difference formula | [Poisson polynomials](cycles.py) |

All five upstream modules matched the pinned files. The external proof in 114 was not independently certified. Its transfer already appears in PR 9397. No upstream submission.

Run `lake build`, `lake env lean batches/022/Cycles22.lean`, `sh batches/022/replay.sh` and `python3 check_index.py` from the root. See the [finite Lean scope](Cycles22.md), [axiom audit](../../checks/Cycles22.json) and [exact checks](../../checks/finite022.log). The combined log incorporates separately executed replays.

Next IDs are 117–121.
