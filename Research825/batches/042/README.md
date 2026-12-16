# Batch 042 · Local IDs 257, 258, 262, 263 and 264

16 December 2026 · [Results](../../RESULTS.md) · [Earlier review](../041/README.md)

All five are partial. The [existing Knuth report](../../Research/Knuth/README.md) already covers 259–261. These five are the pending IDs selected by the saved queue. Their source blobs match the index.

| Local ID | Result and exact test | Last submission examination, 16 December |
|---|---|---|
| [257](257.md) | [Square-class obstructions](thirteen.py) to u = 13 | [5393](https://github.com/google-deepmind/formal-conjectures/pull/5393) added the problem. The [small exclusions](https://github.com/google-deepmind/formal-conjectures/pull/10435) do not decide existence here. |
| [258](258.md) | [Binary norm and class restrictions](fifteen.py) at u = 15 | Same upstream statements. No realization or contradiction for all fields. |
| [262](262.md) | [Cyclic placements](kotzig.py) for trees with added leaves on two adjacent hubs | AItoBit's [10196](https://github.com/google-deepmind/formal-conjectures/pull/10196) closed without merging. The new family leaves general trees open. |
| [263](263.md) | [Local p-adic tests](composite.py) and a [single endpoint certificate](Kurepa42.md) through 2,048 | [535](https://github.com/google-deepmind/formal-conjectures/pull/535) already covers reductions. The sieve leaves infinitely many primes. |
| [264](264.md) | [Resultants for neighboring zero gaps](gaps.py) in a prime field | Same reduction PR. No proof excluding an isolated gap of two. |

No eligible new upstream PR identified in either repository. The bibliographic branches and open checks from [040](../040/README.md) remain pending. The Knuth minimum is an external result covered by [10552](https://github.com/google-deepmind/formal-conjectures/pull/10552). The maxima and cyclic uniqueness results in that report are bounded computations.

Run [replay.sh](replay.sh) and compare [outputs](../../checks/finite042.log). [Thirteen declarations](../../checks/Kurepa42.json) passed local Lean 4.16.0 checks. They use standalone recursions. The transfer to the indexed sums is written. The general p-adic and polynomial arguments have no Lean certificate.

Next pending local IDs are 265–269.
