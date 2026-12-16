# Batch 068 · Local IDs 390–394

16 December 2026 · [Prior review](../067/README.md) · [Results](../../RESULTS.md)

Both source files matched the pinned inventory. Two affirmative deductions depend on an external preprint. Three statements remain partial. Local Lean 4.16.0 and Std compiled [seven checked declarations](../../checks/Scale68.json) for the [conditional discrepancy transfer](Scale68.md). Two fixed-source [replays](replay.sh) agreed with the [log](../../checks/finite068.log). A misplaced dictionary lookup in the independent residue test was corrected before the replays.

| ID | Evidence | Submission decision |
|---|---|---|
| [390](390.md) | [CRT lifts](elliott.py) | The trimmed shell estimate is unproved. [#9456](https://github.com/google-deepmind/formal-conjectures/pull/9456) links different bounds. |
| [391](391.md) | [Rank-two witnesses](height.py) | A lower bound on the error does not disprove either limit. [#9352](https://github.com/google-deepmind/formal-conjectures/pull/9352) addresses the average. |
| [392](392.md) | [Squareclass counts](twists.py) | External transfer. [#9399](https://github.com/google-deepmind/formal-conjectures/pull/9399) already proposes references. |
| [393](393.md) | [Joint signs](signs.py) | Same bibliography PR. No locally checked unconditional formal proof. |
| [394](394.md) | [32 independent points](rank.py) | A fixed lower bound leaves unboundedness open. [#9353](https://github.com/google-deepmind/formal-conjectures/pull/9353) concerns the separate threshold in local ID 398. Reuse this certificate there. |

All cited PRs are third-party contributions. Searches across both upstreams covered Goldfeld, EllipticCurveRank and Elliott–Halberstam, including the Lean file name. The text of #9399 is bibliographic and retains open tags. The external rank claim was checked against the October preprint, without independently validating the full proof. No matching OpenAI solution PR identified. No new PR. The PR change search since 14:19 UTC left earlier decisions through 067 unchanged.

Next pending local IDs are 395–399.
