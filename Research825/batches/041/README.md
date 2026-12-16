# Batch 041 · Local IDs 252–256

16 December 2026 · [Results](../../RESULTS.md) · [Earlier decisions](../040/README.md)

All five source blobs agree with the inventory. One affirmative answer rests on a preprint. The other four statements remain partial. Mathematical arguments, reproducible computations and external attributions are separated in the reports.

| ID | Evidence and replay | Latest submission examination, 16 December |
|---|---|---|
| [252](252.md) | Li's Theorem 1.1 and a second [strict-extremum test](strong.py) | The file introduced by [8650](https://github.com/google-deepmind/formal-conjectures/pull/8650) already cites Li. The smooth-domain bibliography is shared with 251. No duplicate branch or new solution link. |
| [253](253.md) | [Exact single-list search](match.py) for all size-eight XOR profiles | [7818](https://github.com/google-deepmind/formal-conjectures/pull/7818) added the target. Simultaneous changes and arbitrary profiles are unresolved. |
| [254](254.md) | [Mixed-block construction](growth.py) and [recurrence enclosure](Leather41.md) | Same statement PR. The upper bound for all profiles is missing. |
| [255](255.md) | [Integral identities and finite-field tests](values.py) | The small exclusions have [10435](https://github.com/google-deepmind/formal-conjectures/pull/10435). No classification of all positive integers. |
| [256](256.md) | [Clifford parity checks](forms.py) and a two-stage field construction | [5393](https://github.com/google-deepmind/formal-conjectures/pull/5393) added the question. Newly introduced coefficients remain uncontrolled. |

No eligible new submission to either upstream project was identified. The earlier reference branches for 250 and 251 remain separate from any PR. See the [submission checkpoint](../040/README.md) before further work. No subsequent change to a previous decision appeared in the update search.

Run [replay.sh](replay.sh) and compare [outputs](../../checks/finite041.log). Lean 4.16.0 built the local project. [Four axiom reports](../../checks/Leather41.json) cover only the construction recurrence for 254. The analytic passage to the limit and the block substitution are written arguments.

Next pending local IDs are 257, 258, 262, 263 and 264.
