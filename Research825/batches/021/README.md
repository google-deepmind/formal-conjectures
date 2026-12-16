# Batch 021 · Green 75–76

16 December 2026 · [Previous](../020/README.md) · [Queue](../state.json)

| ID | Result and scope | Experiment |
|---|---|---|
| [107](107.md) | Partial. A counterexample to imbalance 100 needs over 10000 points | [Incidence check](hundred.py) |
| [108](108.md) | Partial. Compression of central projection events | [Core tests](constant.py) |
| [109](109.md) | Conditional affirmative. Half-size weak net at threshold 1000 plus an unconditional finite range | [Rational tests](thousand.py) |
| [110](110.md) | Conditional affirmative. Four extreme draws yield threshold 972 | [Sampling and small cases](threshold.py) |
| [111](111.md) | Conditional affirmative. Weak net coefficient 486 and fractional interpretation | [Exact piercing](piercing.py) |

The last three entries share one dependency. [Zerbib's December manuscript](https://hexagonmath.org/2612.01301v1) supplies the linear piercing theorem used to handle a residual family. Its proof has not been independently certified. The sampling argument is written mathematics. No claim of priority or upstream submission.

Run `lake build`, `lake env lean batches/021/Net21.lean`, `sh batches/021/replay.sh` and `python3 check_index.py` from the root. See the [discrete monotone-chain result](Net21.md), [axiom audit](../../checks/Net21.json) and [finite checks](../../checks/finite021.log). Both pinned Green modules matched upstream at the checked revision. The combined log records separately executed batch replays.

Next IDs are 112–116.
