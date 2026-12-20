# Batch 078 · Local IDs 440–444

20 December 2026 · [Prior review](../077/README.md) · [Results](../../RESULTS.md)

Five partial results including a nested rational family for Goodman and a square-base exclusion for repunit collisions.

| ID | Evidence | Submission decision |
|---|---|---|
| [440](440.md) | Coefficient majorization for nested two-pole products. | No reduction from arbitrary p-valent functions. · [Related PR #4435](https://github.com/google-deepmind/formal-conjectures/pull/4435) |
| [441](441.md) | No square smaller base for lengths 3 and even 4 through 24. | The nonsquare case and general lengths remain. · [Related PR #4791](https://github.com/google-deepmind/formal-conjectures/pull/4791) |
| [442](442.md) | Every rooted core through 11 vertices supports a one-leaf extension and further rounds. | The arbitrary core case is unchecked. · [Related PR #4189](https://github.com/google-deepmind/formal-conjectures/pull/4189) |
| [443](443.md) | Polynomial decision for matching and complementary blocks after refinement. | The restricted procedure does not handle arbitrary stable cells. · [Related PR #8103](https://github.com/google-deepmind/formal-conjectures/pull/8103) |
| [444](444.md) | Hall reduction to exceptional subsets after restricting owner labels. | No general proof of the required inequalities. · [Related PR #261](https://github.com/google-deepmind/formal-conjectures/pull/261) |

The linked third-party PRs are source or statement changes by him1411, derekste, walidelkersh, BoltonBailey and smmercuri respectively. [#8203](https://github.com/google-deepmind/formal-conjectures/pull/8203) by mzhorvath1 refactors repunits. The closed [#10473](https://github.com/google-deepmind/formal-conjectures/pull/10473) by devsoniclk concerns caterpillars. [#175](https://github.com/google-deepmind/formal-conjectures/pull/175) by Reklle introduced Grimm. No matching openai/math PR surfaced under the problem names. No independent complete solution, correction of a statement or missing definitive source identified in this batch.

[Lean audit for ID 438](Lean077.md) tracks corrections to the proof source in batch 077.

[Header checks](headers.log) use [source_check.py](source_check.py) with the pinned 91804c04e56b45f7b1a8c398737b9df77a3118d8 and live ecc6eb8fff91580c0a16ad135adae1d1323b2c35 checkout roots in that order. These check statement fidelity only. Research and code assisted by OpenAI ChatGPT.

[Replay](replay.sh) from this directory with Python 3 and assertions enabled. [Recorded output](../../checks/finite078.log). See the scope of the checks above. No locally verified complete upstream proof or independent openai/math contribution. Searches include drafts and closed PRs. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
