# Batch 060 · Local IDs 350–354

16 December 2026 · [Prior review](../059/README.md) · [Results](../../RESULTS.md)

The three current upstream files matched their inventory blobs. One external affirmative result, four partial investigations. No new upstream submission.

| Local ID | Replay and outcome | Latest submission decision |
|---|---|---|
| [350](350.md) | [Coefficient bounds](pillai.py) | Third-party [#10595](https://github.com/google-deepmind/formal-conjectures/pull/10595) and its external bridge already cover Pillai. |
| [351](351.md) | [Finite ranges](nagell.py) and [Lean height exclusion](Shift60.md) | Hotta's recent R17 bound needs an independent audit before a status change. |
| [352](352.md) | [Stationary extension](cerny.py) | A bound for the certificate exceeds the target on an infinite family. |
| [353](353.md) | [Modulus four](four.py) | Strict bounds leave convergence open. |
| [354](354.md) | [Tilted phase models](race.py) | The needed spectral conditions have not been established for all classes. |

The local Lean 4.16 build and [16 axiom checks](../../checks/Shift60.json) passed. [Repeated experiments](replay.sh) agreed with the [log](../../checks/finite060.log). The upstream 4.34.1 project and the external proofs were not built here. The exact height theorem is a partial lemma. Neither an unverified preprint reference nor a partial lemma suffices for a solution PR.

## Earlier submissions

The [pre-batch and older decisions](../034/Review.md), [updates through 046](../046/Review.md), [054 review](../054/README.md) and subsequent reports through 059 remain applicable. The delta search on both upstreams since 13:03 UTC found only third-party [#10669](https://github.com/google-deepmind/formal-conjectures/pull/10669) and [#5497](https://github.com/google-deepmind/formal-conjectures/pull/5497), neither affecting those decisions. The [register](decisions.csv) stores the local evidence digest per previously examined ID for change detection. A carried decision is not a new verification or a new targeted search. No change to previous AItoBit bibliography PRs was identified.

Next pending local IDs are 355–359.
