# Batch 117 · Local IDs 636–640

21 December 2026 · [Prior review](../116/README.md) · [Results](../../RESULTS.md)

External Schanuel consequences for four tower-related statements and log(log 2), with independent rational enclosures.

| ID | Evidence | Submission decision |
|---|---|---|
| [636](636.md) | Third tower level and rational exclusion through denominator 10²². | External premise needed. Related PR concerns level four. · [Related PR #10468](https://github.com/google-deepmind/formal-conjectures/pull/10468) |
| [637](637.md) | Fourth tower level and digit count. | Status review needed. Conditional prior work is separate. · [Related PR #10468](https://github.com/google-deepmind/formal-conjectures/pull/10468) |
| [638](638.md) | Integer exclusion from transcendence, with a precise limit on the prefix test. | Prior conditional proposal closed. No unconditional local replay. · [Related PR #10468](https://github.com/google-deepmind/formal-conjectures/pull/10468) |
| [639](639.md) | Independence of π and its logarithm. | Same external premise. No stand-alone registered proof confirmed. |
| [640](640.md) | Two-generator deduction for log(log 2). | Paper argument only. No local formal bridge. |

**Scope.** [Argument, credits and arithmetic](argument.md). Run sh replay.sh with Python 3.11 and the previous batch's bounds.py. The third-party induction is credited to Kuberwastaken. The local four-target wrapper leaves complex Schanuel explicit. No local verification of OpenAI's dependency tree. The result on log(log 2) is a separate paper argument.

**Submission review.** Searched both upstreams and drafts by name, tower terminology and declaration. The third-party [#10468](https://github.com/google-deepmind/formal-conjectures/pull/10468) closed without merge. It records a pending Palomar reference for the conditional statement and a scope objection. No duplicate or personal registration. The original unconditional declarations would need a separate literature assessment, human-authored issue and substantive description under the [contribution rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md). The OpenAI work is an input and no defect was found.

**Build audit.** The first workflow verified the pinned dependency and compiled it, then failed to find the built Formal Conjectures module because the source directory shadowed the build path. The revised command searches Lake's build path first. Replayed PiTower.lean from the pinned source. OpenAI's Schanuel proof was not replayed. ChatGPT agent review116 also checked the paper argument extending 640 to prime logarithms and tower values.

[Tower.lean](Tower.lean) passed [CI 50706402930](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50706402930).

```
2026-12-21T01:23:16.6925658Z 'PiTower.algebraicIndependent_five' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-21T01:23:16.6926650Z 'PiTower.pi_pow_pi_pow_pi_pow_pi_ne_int' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-21T01:23:16.6927519Z 'Batch117.tower_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite117.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and 280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
