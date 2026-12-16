# Batch 044 · Local IDs 270–274

16 December 2026 · [Results](../../RESULTS.md) · [Earlier review](../043/README.md)

Four partial results and one external affirmative answer. All five indexed source blobs matched. The count for 272 refers to a theorem stated in three preprints. It does not imply a new formal proof.

| Local ID | Result and replay | Submission review on 16 December |
|---|---|---|
| [270](270.md) | [Projection discrepancy at order twelve](plane.py) | [4449](https://github.com/google-deepmind/formal-conjectures/pull/4449) introduced the question. No existence decision for eleven squares. |
| [271](271.md) | [Reversible long-row extension](tableau.py) | [1385](https://github.com/google-deepmind/formal-conjectures/pull/1385) and [4554](https://github.com/google-deepmind/formal-conjectures/pull/4554) concern the formal setting. Shorter bands remain. |
| [272](272.md) | Three full external claims and [independent three-level checks](mms.py) | [5191](https://github.com/google-deepmind/formal-conjectures/pull/5191) added the question. [9310](https://github.com/google-deepmind/formal-conjectures/pull/9310) links only a restricted range. No verified full Palomar link here. |
| [273](273.md) | [Shift and correlation tests](density.py) | [7987](https://github.com/google-deepmind/formal-conjectures/pull/7987) covers Kolberg. Wang improves lower bounds, leaving density open. |
| [274](274.md) | [Polynomial reduction](Ono44.md) and [period tests](lambert.py) | [6518](https://github.com/google-deepmind/formal-conjectures/pull/6518) added the statements. The individual progression problem remains. |

AItoBit has two new comment-only proposals, [MMS references](https://github.com/AItoBit/formal-conjectures/commit/7edfd3f07dc0e7c31211127354fcdb9f0c714e01) and [Wang's bound](https://github.com/AItoBit/formal-conjectures/commit/760ac78d3298ab538ff33788690fbdafd82dc599). Both were read back on the fork. Neither is an upstream PR. The upstream module builds and human-written descriptions under [DeepMind's rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib conventions](https://mathlib.org/contribute/index.html) remain outstanding. No eligible openai/math submission identified. No change in the DeepMind PR update search since 05:30 UTC requiring a new submission for the [earlier register](../037/Review.md) or [040 proposals](../040/README.md).

Run [replay.sh](replay.sh) and compare [outputs](../../checks/finite044.log). [Seven standalone declarations](../../checks/Ono44.json) compiled with Lean 4.16.0 and passed the axiom audit. The modular calculation, literature claims and upstream modules were outside that build.

Next pending local IDs are 275–279.
