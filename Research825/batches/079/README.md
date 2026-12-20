# Batch 079 · Local IDs 445–449

20 December 2026 · [Prior review](../078/README.md) · [Results](../../RESULTS.md)

One external affirmative for Gyárfás–Sumner. Four partial results include a cycle blow-up proof for the two Hajós thresholds and a near-square bound for Hall.

| ID | Evidence | Submission decision |
|---|---|---|
| [445](445.md) | A necessary factorial inequality and cut restrictions on a shortest failure. | Smooth blocks are not excluded in general. · [Related PR #261](https://github.com/google-deepmind/formal-conjectures/pull/261) |
| [446](446.md) | Hodor, Illingworth, Micek and Steiner have an external proof of the complete statement. | An author already proposed the exact link. No duplicate or independent build. · [Related PR #10695](https://github.com/google-deepmind/formal-conjectures/pull/10695) |
| [447](447.md) | Restrictions on normalizing symmetries at order 3452. | No general construction or obstruction. · [Related PR #8711](https://github.com/google-deepmind/formal-conjectures/pull/8711) |
| [448](448.md) | The six threshold implies five. Both hold for arbitrary clique blow-ups of cycles. | Six-critical graphs in general remain. · [Related PR #8658](https://github.com/google-deepmind/formal-conjectures/pull/8658) |
| [449](449.md) | Uniform lower bound in an unbounded near-square window. | No control of cancellation on the complement. · [Related PR #10607](https://github.com/google-deepmind/formal-conjectures/pull/10607) |

[HallWindow.lean](HallWindow.lean) passed [CI run 50624175459](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50624175459) with warnings treated as errors. Source compared byte for byte with the workflow. These are partial integer lemmas. The output of #print axioms was

```
2026-12-20T12:20:41.3378509Z 'Batch079.identity' depends on axioms: [propext, Quot.sound]
2026-12-20T12:20:41.3397897Z 'Batch079.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T12:20:41.3398318Z 'Batch079.window' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All related PRs in the table are by other contributors. In order they are smmercuri’s condition fix, RaphaelSteiner21’s open full-result reference, koolkao’s first-cases proposal, yooeonwoo’s links for different thresholds and synsis’s weak conditional result. [#10834](https://github.com/google-deepmind/formal-conjectures/pull/10834) concerns radius two only. [#10783](https://github.com/google-deepmind/formal-conjectures/pull/10783) adds the Danilov reference for larger exponents. The Hall search included the multi-link [draft #7660](https://github.com/google-deepmind/formal-conjectures/pull/7660). No corresponding openai/math PR found by the name searches. The [prior audit](../077/earlier.md) still applies. No change in eligibility found in the PR delta since 12:00 UTC.

[Header checks](headers.log) use [source_check.py](source_check.py) with the pinned 91804c04e56b45f7b1a8c398737b9df77a3118d8 and live ecc6eb8fff91580c0a16ad135adae1d1323b2c35 checkout roots in that order. These check statement fidelity only. Research and code assisted by OpenAI ChatGPT.

[Replay](replay.sh) from this directory with Python 3 and assertions enabled. [Recorded output](../../checks/finite079.log). See the scope of the checks above. No locally verified complete upstream proof or independent openai/math contribution. Searches include drafts and closed PRs. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
