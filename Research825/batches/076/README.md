# Batch 076 · Local IDs 430–434

20 December 2026 · [Prior review](../075/README.md) · [Results](../../RESULTS.md)

One external affirmative with a Lean transfer. Four partial results include a conditional restriction at primorials and characteristic-free Hilbert series examples.

| ID | Evidence | Submission decision |
|---|---|---|
| [430](430.md) | 148932 adjacent prime pairs checked with certified inequalities. | Uniform gap bound missing. · [Related PR #8058](https://github.com/google-deepmind/formal-conjectures/pull/8058) |
| [431](431.md) | OpenAI Flint Hills theorem plus the double-angle identity. Lean transfer checked. | Related third-party Flint link and closed #9384. Cookson proposal needs human review. · [Related PR #9444](https://github.com/google-deepmind/formal-conjectures/pull/9444) |
| [432](432.md) | A necessary shape for a composite offset assuming Firoozbakht. | Depends on 430 and leaves a semiprime range. · [Related PR #3714](https://github.com/google-deepmind/formal-conjectures/pull/3714) |
| [433](433.md) | Steiner witnesses with unit minors for specific mixed degrees. | Restricted degrees and designs. · [Related PR #8204](https://github.com/google-deepmind/formal-conjectures/pull/8204) |
| [434](434.md) | Kirkman families and eight squares with any number of quintics in all characteristics. | Missing the arbitrary degree lists. · [Related PR #8204](https://github.com/google-deepmind/formal-conjectures/pull/8204) |

[Lean verification log for 074–076](lean-checks.md). The [corrected Hills run](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50618090972) verifies a pointwise identity and a conditional transfer from the exact published input type. The OpenAI import graph was not rebuilt. The earlier lattice reference edit passed [its statement build](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50617455143).

Theaustinhatfield's closed #3135 addresses a different, already tagged consequence. Joshuasteier's #3714 and mzhorvath1's #8204 concern source statements. No new PR covering these general conjectures or the cited four-variable report was identified. The separate Cookson status change in [our fork](https://github.com/AItoBit/formal-conjectures/commit/88cbc6ee46d8d1a3453ccbe7299141f43831a2cd) is a proposal for human review, with the original statement placeholder intact. [Statement build log](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50618123169) for this edit only. [Issue #6909](https://github.com/google-deepmind/formal-conjectures/issues/6909) expressly excludes Cookson. A new issue and substantive PR description would need human authorship under [the repository process](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [AI conventions](https://mathlib.org/contribute/index.html). No Palomar submission. No corresponding openai/math PR found for Firoozbakht, Cookson, Flint Hills, Fortunate or either spelling of Fröberg.

[Header checks](headers.log) use [source_check.py](source_check.py) with the pinned 91804c04e56b45f7b1a8c398737b9df77a3118d8 and live ecc6eb8fff91580c0a16ad135adae1d1323b2c35 checkout roots in that order. These check statement fidelity only. Research and code assisted by OpenAI ChatGPT.

[Replay](replay.sh) from this directory with Python 3 and assertions enabled. [Recorded output](../../checks/finite076.log). See the scope of the checks above. No locally verified complete upstream proof or independent openai/math contribution. Searches include drafts and closed PRs. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
