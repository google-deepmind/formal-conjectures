# Batch 120 · Local IDs 651–655

21 December 2026 · [Prior review](../119/README.md) · [Results](../../RESULTS.md)

Five partial results including simultaneous local prescriptions in varying quadratic fields and an orbit construction at order 172.

| ID | Evidence | Submission decision |
|---|---|---|
| [651](651.md) | Additive domination bound for arbitrary bases with attached pentagons. | Single-root interface needed. · [Related PR #8714](https://github.com/google-deepmind/formal-conjectures/pull/8714) |
| [652](652.md) | Trace test and independent Fibonacci check through 500,000. | No prime witness or general exclusion. · [Related PR #210](https://github.com/google-deepmind/formal-conjectures/pull/210) |
| [653](653.md) | Second-order harmonic quotient and its exact replay. | No unbounded family of zeros. · [Related PR #5550](https://github.com/google-deepmind/formal-conjectures/pull/5550) |
| [654](654.md) | All finite local profiles realized with positive density in the trace parameter. | This varies the field. The target fixes it. · [Related PR #5550](https://github.com/google-deepmind/formal-conjectures/pull/5550) |
| [655](655.md) | Thirteen exact Gram checks and an interval argument through weight 88 using external results. | No uniform treatment near the Hadamard endpoint. · [Related PR #9553](https://github.com/google-deepmind/formal-conjectures/pull/9553) |

**Scope.** The trace lemma operates in a commutative ring with a square-zero error. It checks the algebraic step only. Two exclusions use the actual upstream definition, identical in both revisions. The witness corollary assumes infinitude. Neither squarefree density nor fixed-field infinitude was verified in Lean. Scripts 652–654 use [lucas.py](lucas.py). Run sh replay.sh with Python 3.11 and assertions enabled. ChatGPT agents union119 and vaught119 contributed the graph and matrix work. Agent untouch119 reviewed the varying-field argument. The orbit search adds a thirteenth Gram check to the twelve initial checks.

**Submission review.** Searched both upstreams including drafts by file and topic. Third-party draft [#7660](https://github.com/google-deepmind/formal-conjectures/pull/7660) concerns weaker bounds and [#9553](https://github.com/google-deepmind/formal-conjectures/pull/9553) concerns an asymptotic variant. The varying-field result has different quantifiers. No full target proof or OpenAI correction established. The [previous review](../119/README.md) records contribution rules and pending human review.

[Trace.lean](Trace.lean) passed [CI 50713356261](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50713356261).

```
2026-12-21T02:24:14.7575774Z 'Batch120.trace_test' depends on axioms: [propext, Quot.sound]
2026-12-21T02:24:14.7576670Z 'Batch120.exclude_two' depends on axioms: [propext]
2026-12-21T02:24:14.7577181Z 'Batch120.exclude_five' depends on axioms: [propext]
2026-12-21T02:24:14.7577810Z 'Batch120.witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite120.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and 280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.

**Concurrent activity for 646.** AItoBit's [#10998](https://github.com/google-deepmind/formal-conjectures/pull/10998) appeared open and non-draft during this review. Its tests assume twin-prime infinitude and deduce weaker statements. This is separate from the Chen split and is not a solution, citation or submission made in this run. No changes made to it.
