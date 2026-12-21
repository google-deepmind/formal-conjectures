# Batch 121 · Local IDs 656–660

21 December 2026 · [Prior review](../120/README.md) · [Results](../../RESULTS.md)

Five partial results including a support criterion and joint limit laws for counts at adjacent bases.

| ID | Evidence | Submission decision |
|---|---|---|
| [656](656.md) | A sufficient cycle-support condition without stabilization. | No reduction for arbitrary noncommuting cycle labels. · [Related PR #10172](https://github.com/google-deepmind/formal-conjectures/pull/10172) |
| [657](657.md) | A four-orbit condition and an adjacent-base density argument. | An average cannot decide the fixed pair. · [Related PR #5311](https://github.com/google-deepmind/formal-conjectures/pull/5311) |
| [658](658.md) | Second-order floor sums and cubic checks of both known examples. | No exclusion of further primes. · [Related PR #5311](https://github.com/google-deepmind/formal-conjectures/pull/5311) |
| [659](659.md) | Joint Gaussian limit for varying bases even conditional on avoiding simultaneous hits. | The required fixed-base lower bound remains open. · [Related PR #5311](https://github.com/google-deepmind/formal-conjectures/pull/5311) |
| [660](660.md) | Central binomial test and incompatibility with infinitude. | No list exhaustion. The related PR concerns composites. · [Related PR #10535](https://github.com/google-deepmind/formal-conjectures/pull/10535) |

**Scope.** Run sh replay.sh with assertions enabled in Python 3.11. Scripts 657–660 use [arithmetic.py](arithmetic.py). The shared base scan is in [657](657.py). The three Lean results cover products of powers at a common prime, exclusion of the four listed values for that conjunction and the implication from 659 to the negation of 660. They do not prove any of the five targets. No Lean verification of the distributional arguments or Whitehead reduction. ChatGPT agent vaught119 contributed the group-ring work.

**Submission review.** Searched both upstreams including drafts by file and topic. Third-party [#5311](https://github.com/google-deepmind/formal-conjectures/pull/5311) introduced the prime questions. [#10535](https://github.com/google-deepmind/formal-conjectures/pull/10535) targets composites, [#10172](https://github.com/google-deepmind/formal-conjectures/pull/10172) a special group case. No full proof or verified OpenAI correction to submit. [Previous review](../119/README.md) records contribution rules.

**Follow-up.** For AItoBit, [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) (406, bibliographic), [#10998](https://github.com/google-deepmind/formal-conjectures/pull/10998) (646, implications) and [#10951](https://github.com/google-deepmind/formal-conjectures/pull/10951) (707, bound) were open and non-draft. The Goldbach threshold [#11003](https://github.com/google-deepmind/formal-conjectures/pull/11003) (related to 439) moved from draft to open non-draft. The box reduction [#11004](https://github.com/google-deepmind/formal-conjectures/pull/11004) (765) was an open draft. These are status checks only. They are separate from this work.

The [initial run](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50714223082) failed on kernel recursion depth in the concrete exclusions. The revision checks the divisor conditions directly and increases the local recursion limit.

**Mirror checkpoint.** After batch 120, a separate process opened AItoBit draft [#11001](https://github.com/google-deepmind/formal-conjectures/pull/11001) against DeepMind from the same research-825 branch. Its 3,029-file diff is not a proposed solution. Keep batch 121 on the [staging branch](https://github.com/AItoBit/formal-conjectures/tree/staging-825-batch-121/Research825) in that fork to avoid expanding the upstream draft. Reconcile this mirror before the next batch after checking the PR state and both branch tips. Preserve any intervening changes. No change to that draft was requested as a research result.

[Implications.lean](Implications.lean) passed [CI 50714892134](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50714892134).

```
2026-12-21T02:37:06.3248459Z 'Batch121.smooth_base' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-21T02:37:06.3249452Z 'Batch121.common_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-21T02:37:06.3250201Z 'Batch121.infinite_refutes_list' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite121.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and 280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
