# Batch 045 · Local IDs 275–279

16 December 2026 · [Results](../../RESULTS.md) · [Earlier decisions](../044/README.md)

Five partial results. The three upstream source blobs match the five indexed signatures. The two Pfister questions separate a value function from the proposed exponential formula. The two complexity questions separate a universal proof translator from a universal search target.

| Local ID | Result and replay | Latest submission examination on 16 December |
|---|---|---|
| [275](275.md) | [Quartic test](length.py) and an exact length-five family | [5343](https://github.com/google-deepmind/formal-conjectures/pull/5343) gives the question. The known lower bound does not determine the value. |
| [276](276.md) | [Polynomial length eight](levels.py) with a denominator restriction | [6834](https://github.com/google-deepmind/formal-conjectures/pull/6834) cites the upper bound and Cassels. Nonlinear denominators remain. |
| [277](277.md) | [One prescribed prime](tuples.py) with squarefree companions | [5770](https://github.com/google-deepmind/formal-conjectures/pull/5770) assumes a related statement. No general simultaneous-prime proof. |
| [278](278.md) | [Guarded transfer](proofs.py) and a conditional complete search problem | [9218](https://github.com/google-deepmind/formal-conjectures/pull/9218) is a third-party reference to a conditional result. Uniform translation is stronger than the hypothesis. |
| [279](279.md) | [Tagged sums](Search45.md) and [affine tests on XOR fibers](cover.py) | [5847](https://github.com/google-deepmind/formal-conjectures/pull/5847) introduced the question. The equivalent obstruction is unproved. |

No eligible submission in either upstream. The DeepMind PR update search since 05:30 UTC found no change to the prior decisions, including the [earlier register](../037/Review.md) and AItoBit bibliography branches in [040](../040/README.md) and [044](../044/README.md). No complexity class separation is claimed.

Run [replay.sh](replay.sh) and compare [outputs](../../checks/finite045.log). Two runs agreed. [Nine standalone declarations](../../checks/Search45.json) passed Lean 4.16.0 and named axiom checks under explicit model hypotheses. The proof of the affine test criterion is written separately. No upstream module build claimed.

Next pending local IDs are 280–284.
