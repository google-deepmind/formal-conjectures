# Batch 049 · Local IDs 295–299

16 December 2026 · [Prior review](../046/Review.md) · [047](../047/README.md) · [048](../048/README.md) · [Results](../../RESULTS.md)

The three upstream source files agree with the indexed blobs. One external answer with a written transfer and four partial results. The Serre statements have different quantifiers. Nothing here proves that the cutoff 37 works for every non-CM curve.

| ID | Evidence and reproducible test | Submission examination on 16 December |
|---|---|---|
| [295](295.md) | [CM and basis tests](uniform.py). External theorem for a very large uniform bound, with independent checks reported by Sutherland. | Third-party [5335](https://github.com/google-deepmind/formal-conjectures/pull/5335) introduced the question. No compiled Lean bridge or matching registry record confirmed here. |
| [296](296.md) | [3,572 finite-field comparisons](bound.py), with one-prime and two-prime certificates for subfamilies. | The remaining levels have not been exhausted. |
| [297](297.md) | [Two-vector estimate](orbit.py) gives a factor 1.091698 for order four. | Strengthens the numerical factor in [8999](https://github.com/google-deepmind/formal-conjectures/pull/8999) on paper. Exact equality and upstream verification absent. |
| [298](298.md) | [Successor-cardinal reduction](large.py) and tests of the grading conditions. | Missing construction in ZFC. |
| [299](299.md) | [A compact remainder obstruction](weak.py) and [Lean characterization by sequences](Bases49.md). | The conditional examples in [3156](https://github.com/google-deepmind/formal-conjectures/pull/3156) do not supply a ZFC solution. |

These linked PRs are third-party contributions. Both upstream update searches since 06:15 UTC showed no change to the previous register. No new PR. Earlier AItoBit documentation proposals still need upstream builds and human descriptions.

Two [finite replays](replay.sh) agreed with [this log](../../checks/finite049.log). Lean 4.16.0 built the local project. [Eight named declarations](../../checks/Bases49.json) use only the standard propext, Classical.choice and Quot.sound. The formalized weak bases are standalone. No local Lean verification of the Serre transfer, spectral estimate or compact cardinal arguments.

Next pending local IDs are 300–304.
