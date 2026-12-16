# Batch 069 · Local IDs 395–399

16 December 2026 · [Prior review](../068/README.md) · [Results](../../RESULTS.md)

The five statements in [EllipticCurveRank](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/EllipticCurveRank.lean) ask three growth questions, one existence question and one exact rank question. Two fixed-source [replays](replay.sh) agreed with the [log](../../checks/finite069.log). Local Lean 4.16.0 and Std checked [eight declarations](../../checks/Basis69.json) for the [binary certificate and conditional descent](Basis69.md). The reduction maps and finrank bridge remain written arguments.

| ID | Evidence | Submission decision |
|---|---|---|
| [395](395.md) | [Averaging criterion and a member](finite.py) | Finiteness above 21 remains open in this work. |
| [396](396.md) | [Two marked points](growth.py) | Growth for rank one and a rank-two lower bound leave the universal statement open. [#4995](https://github.com/google-deepmind/formal-conjectures/pull/4995) corrected the quantifier. |
| [397](397.md) | [231 points on eleven curves](twentyone.py) | A finite lower count cannot certify the required asymptotic upper bound. |
| [398](398.md) | [Rank at least 32 and saturation](lattice.py) | Written proof with a known witness. Mira Leung's [#9353](https://github.com/google-deepmind/formal-conjectures/pull/9353) already links a formal solution. |
| [399](399.md) | [Independent lower bound](exact.py) and external upper bound | [#5309](https://github.com/google-deepmind/formal-conjectures/pull/5309) addresses lower bounds. The Rankbound witness and the full equality have not been independently replayed and formalized here. |

All cited PRs are third-party contributions. Searches covered the file, the curve declaration and Rankbound, plus the upstream change window since 14:24 UTC. No change affecting earlier decisions found in that window. No new PR to either upstream. The external analytic theorem is already part of openai/math. The equality deduction remains dependent on external computation, so a change of solution status would be premature.

Next pending local IDs are 400–404.
