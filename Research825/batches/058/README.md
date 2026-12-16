# Batch 058 · Local IDs 340–344

16 December 2026 · [Prior review](../057/README.md) · [Results](../../RESULTS.md)

All four source files matched the pinned catalog. The two Brocard quantifiers are separate. The distinct length-five question for Büchi belongs to a later batch.

| ID | Evidence and replay | Submission review |
|---|---|---|
| [340](340.md) | [Integral column obstruction](brauer.py) | General preprint claims lack a complete dependency audit. |
| [341](341.md) | [Bounded polynomial witnesses](brennan.py) and external upper bound | Osgood001's [#8175](https://github.com/google-deepmind/formal-conjectures/pull/8175) already targets this exact result. |
| [342](342.md) | [Reflected pairs](brocard.py) | Finite checks and a limitation of narrow search windows. |
| [343](343.md) | [Two checks of a failed auxiliary inequality](eventual.py) | The sparsity estimate still permits infinitely many exceptions. |
| [344](344.md) | [Integer moment bounds](buchi.py) | No length bound independent of height. |

The local Lean 4.16.0 build and [eleven axiom checks](../../checks/Step58.json) passed for the [elementary sequence lemmas](Step58.md). The first replay comparison spanned a script edit during development. Two subsequent [replays](replay.sh) with fixed script hashes agreed with the [recorded output](../../checks/finite058.log). No formal verification of the measure argument or combined upstream build. Neither upstream showed any fresh change affecting the earlier dispositions in the update search since 13:03 UTC. No new PR sent.

Next pending local IDs are 345–349.
