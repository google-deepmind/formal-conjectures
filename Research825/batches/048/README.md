# Batch 048 · Local IDs 290–294

16 December 2026 · [Pre-001 and prior review](../046/Review.md) · [047](../047/README.md) · [Results](../../RESULTS.md)

The two source blobs match the index. Two externally answered statements and three partial results. The external answers cover fixed primitive characters, including modulus one. They do not imply either assertion of density one.

| ID | Mathematical evidence | Submission decision on 16 December |
|---|---|---|
| [290](290.md) | [Exact comparison](strict.py) gives the witness 37/55 from Ursin's unconditional bound. | External proof, independent kernel replay and Palomar record unconfirmed. |
| [291](291.md) | [243 models](line.py) of a weighted Hermite matrix. | No asymptotic signature estimate. |
| [292](292.md) | External strict bound and supplementary triple argument. [8,192 failed transfers](distinct.py) out of 32,768 profiles. | Same external verification gap as 290. |
| [293](293.md) | [Grid parity and spanning tree bounds](grid.py) tested at 3,645 configurations with scale. | Sublinear parity loss still needed. |
| [294](294.md) | [15,790 placements](ringel.py) at the leaf threshold and [two equivalences](Cyclic48.md) for a fixed placement. | General construction missing. AItoBit [10196](https://github.com/google-deepmind/formal-conjectures/pull/10196) already covers a related reduction. |

The Ursin revision matches both theorem headers and six definitions by source comparison. No push workflow run was returned for that revision. This review does not certify external dependencies. Third-party [8460](https://github.com/google-deepmind/formal-conjectures/pull/8460) and [8466](https://github.com/google-deepmind/formal-conjectures/pull/8466) concern ζ. Neither upstream showed an eligible new submission. The update searches since 06:09 UTC gave no change to the prior register. Earlier AItoBit bibliographic candidates still lack the upstream build and a human description. No PR sent.

[Replay](replay.sh) agreed twice with [the log](../../checks/finite048.log). The standalone Lean 4.16.0 build and [11 axiom checks](../../checks/Cyclic48.json) passed with only propext and Quot.sound in the lists. The Mathlib graph bridge and analytic derivations remain written.

Next pending local IDs are 295–299.
