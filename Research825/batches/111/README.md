# Batch 111 · Local IDs 606–610

21 December 2026 · [Prior review](../110/README.md) · [Results](../../RESULTS.md)

Two external exact values for squares and three partial results.

| ID | Evidence | Submission decision |
|---|---|---|
| [606](606.md) | Effective two-prime classification up to the Mersenne branch. | Unrestricted support remains. · [Related PR #4030](https://github.com/google-deepmind/formal-conjectures/pull/4030) |
| [607](607.md) | Envelope and exhaustive one- and two-mark changes on 28 rulers. | No unbounded family. · [Related PR #5845](https://github.com/google-deepmind/formal-conjectures/pull/5845) |
| [608](608.md) | Exact Trump endpoint and external global optimality result. | Global exclusions not independently replayed. |
| [609](609.md) | Degree-18 Bidwell endpoint from external verification. | External native checks outside our Lean standard. |
| [610](610.md) | Certified local optimum and feasible side below 9.3580199592. | Exact global identification pending. |

**Scope.** For 606 the two-prime restriction is essential. For 607 the Lean envelope and the finite neighborhood search have different scopes. For 608 and 609 the algebraic answers depend on the Squares Project's reported global certificates. The experiments independently certify feasibility at the proposed optimum for 608 and slightly above it for 609. For 610 the global computation is published, but matching its exact endpoint to our local certificate needs further work. Kept partial. Run sh replay.sh with Python 3.11 and SymPy 1.14. ChatGPT agents snake9 and smallcm contributed the geometry reports.

**Submissions.** Searched both upstreams including drafts, also by container type, number and source. [#5845](https://github.com/google-deepmind/formal-conjectures/pull/5845) corrects the optimization predicate. Neither the global geometric certificates nor an exact Lean answer substitution were fully verified here. A substantive status change needs human assessment and a human-written description under [the repository rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib conventions](https://mathlib.org/contribute/index.html). No checked change for OpenAI. For earlier ID 672 both [#10484](https://github.com/google-deepmind/formal-conjectures/pull/10484) by raidwaleed and [#10992](https://github.com/google-deepmind/formal-conjectures/pull/10992) by realyoumingliu were open third-party solution submissions. No duplicate. Earlier evidence carried forward after hash and PR delta checks.

[Envelope.lean](Envelope.lean) passed [CI 50693991264](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50693991264).

```
2026-12-20T23:25:43.3174834Z 'Batch111.envelope' depends on axioms: [propext, Quot.sound]
2026-12-20T23:25:43.3175602Z 'Batch111.excludes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite111.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and f631cfca0a560cfd22d4805c7eae26338ece7f56. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
