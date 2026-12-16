# Batch 046 · Local IDs 280–284

16 December 2026 · [Results](../../RESULTS.md) · [Earlier review](../045/README.md) · [Submission register](Review.md)

Five partial results. The three upstream source blobs match the five indexed signatures. No separation of complexity classes, general coloring theorem or higher zeta moment asymptotic is claimed.

| Local ID | Result and replay | Latest submission examination on 16 December |
|---|---|---|
| [280](280.md) | [Sharp table-query bound](up.py) | [5847](https://github.com/google-deepmind/formal-conjectures/pull/5847) introduced the question. A general reduction can inspect code. |
| [281](281.md) | [Balanced pairs and certified covers](paired.py) | [5541](https://github.com/google-deepmind/formal-conjectures/pull/5541) concerns disjoint pairs. The required enumeration remains hypothetical. |
| [282](282.md) | [Density criterion](compact.py) and [coloring compactness](Model46.md) | [9152](https://github.com/google-deepmind/formal-conjectures/pull/9152) links a special case. Dense critical cores remain. |
| [283](283.md) | [Private colors in Gallai components](reed.py) | The same third-party link concerns triangle-free degree six only. The palette condition is restrictive. |
| [284](284.md) | [Laplace inversion tests](moments.py) | [8349](https://github.com/google-deepmind/formal-conjectures/pull/8349) and [8611](https://github.com/google-deepmind/formal-conjectures/pull/8611) reference special cases. Even the sixth moment limit remains unproved here. |

## Quantifier and verification audit

[Independent checks](audit.py) compare all 1,024 clause-by-clause evaluations in the finite SAT experiment of [278](../045/278.md) with an explicit truth-table mask implementation. The two calculations agree on 95 satisfiable and 161 unsatisfiable formulas. They also agree on 584 collisions among satisfiable formulas. There is no inference about arbitrary inputs.

For 282, every proper nonempty prefix of the tested odd cycles admits exactly two colorings with two labeled colors. None extends to a two-coloring of the full cycle. Every cutoff can miss an obstruction by taking a longer odd cycle. [Model46](Model46.lean) requires colorings for **every** prefix with the same palette bound. We checked the import, types and [axioms of eight declarations](../../checks/Model46.json) in Lean 4.16.0. The association with the graph invariants is written and the finite estimate remains a hypothesis.

Run [replay.sh](replay.sh) and compare [outputs](../../checks/finite046.log). An earlier run used a different graph family. Two runs of the final six scripts agreed byte for byte. The graph count in the final version is 2,704.

Next pending local IDs are 285–289.
