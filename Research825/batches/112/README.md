# Batch 112 · Local IDs 611–615

21 December 2026 · [Prior review](../111/README.md) · [Results](../../RESULTS.md)

One external packing value and four partial results.

| ID | Evidence | Submission decision |
|---|---|---|
| [611](611.md) | Pirl radius from nor's proof and exact feasibility check. | Existing third-party answer PR. · [Related PR #8938](https://github.com/google-deepmind/formal-conjectures/pull/8938) |
| [612](612.md) | Two tangent comparisons and 17710 tests. | No uniform precision guarantee. · [Related PR #9219](https://github.com/google-deepmind/formal-conjectures/pull/9219) |
| [613](613.md) | Bit bound after square-class cancellation. | Only logarithmic residual rank. · [Related PR #9219](https://github.com/google-deepmind/formal-conjectures/pull/9219) |
| [614](614.md) | Bounded towers over certain fixed fields. | Arbitrary characteristic zero unresolved. · [Related PR #8204](https://github.com/google-deepmind/formal-conjectures/pull/8204) |
| [615](615.md) | Cycle-profile exclusions across 172 parameter sets. | No design or unrestricted obstruction. · [Related PR #3524](https://github.com/google-deepmind/formal-conjectures/pull/3524) |

**Scope.** Run sh replay.sh with Python 3.11 and SymPy 1.14. For 611 the global computation remains external. For 612 and 613 only the two Boolean identities are checked in Lean. In particular there is no formal polynomial runtime claim. For 614 the argument uses the preprint's separation proposition. For 615 the counts exclude symmetry profiles only. ChatGPT agents snake9 and smallcm contributed to 611 and 614.

**Submission review.** Searched both upstreams including closed and draft proposals. [#8938](https://github.com/google-deepmind/formal-conjectures/pull/8938) by bocowgill already proposes the value and status for 611 without an internal Lean solution. Closed [#9219](https://github.com/google-deepmind/formal-conjectures/pull/9219) by mcmorrod-web addresses a stronger reduction than the single-output identity here. No reason found to resubmit it. Neither a uniform runtime bound nor an unrestricted characteristic-zero theorem nor the required design has been verified. No complete correction for OpenAI. Earlier decisions retained after evidence hash and upstream delta checks. Merged [#10791](https://github.com/google-deepmind/formal-conjectures/pull/10791) concerns the factorial equation, distinct from the prime-count questions in 342 and 343.

[Radicals.lean](Radicals.lean) passed [CI 50694691548](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50694691548).

```
2026-12-20T23:32:28.4356449Z 'Batch112.single' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T23:32:28.4357348Z 'Batch112.padding' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite112.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and f631cfca0a560cfd22d4805c7eae26338ece7f56. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
