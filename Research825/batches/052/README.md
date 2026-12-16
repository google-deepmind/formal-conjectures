# Batch 052 · Local IDs 310–314

16 December 2026 · [Prior review](../046/Review.md) · [Latest checkpoint](../051/README.md) · [Results](../../RESULTS.md)

Five partial results. The four upstream source blobs agree with the inventory. Per-ID mathematical and submission audits are linked below.

| ID | Evidence and replay | Submission decision |
|---|---|---|
| [310](310.md) | [Definite form in degree seven](albert.py) | Obstruction to one construction. The example itself is cyclic. |
| [311](311.md) | [Sparse square shifts](absolute.py) | The needed arithmetic estimate remains open. |
| [312](312.md) | [Discrepancy over moving bases](somebase.py) | A fixed base is missing. |
| [313](313.md) | [Two unbounded final exponents](odd.py) and [factor identities](Divisor52.md) | Restricted supports and prefixes. |
| [314](314.md) | [Tripling construction](cycles.py) tested through one profile on 729 vertices | The construction needs special cycle lengths. |

The linked PRs in the five reports are third-party contributions. Both upstream update searches since 06:25 UTC returned no changes to the earlier decisions. The [pre-batch register](../034/Review.md), later reviews through 051 and the five AItoBit documentation proposals still apply. The latter lack upstream builds and human descriptions. No PR sent.

Two [finite replays](replay.sh) agreed with [the log](../../checks/finite052.log). The local project built on Lean 4.16.0 and [ten named axiom checks](../../checks/Divisor52.json) showed only standard dependencies. These proofs use a standalone arithmetic model.

Next pending local IDs are 315–319.
