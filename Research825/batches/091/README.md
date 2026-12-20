# Batch 091 · Local IDs 506–510

20 December 2026 · [Prior review](../090/README.md) · [Results](../../RESULTS.md)

Five partial results including explicit area bounds and a continued-fraction algorithm for recovering Markov triples from the maximum.

| ID | Evidence | Submission decision |
|---|---|---|
| [506](506.md) | Attraction propagates throughout an interior component. | No seed in an arbitrary component. · [Related PR #1569](https://github.com/google-deepmind/formal-conjectures/pull/1569) |
| [507](507.md) | Exterior and period-three coefficients give a rigorous positive upper bound. | Positive slack remains. · [Related PR #112](https://github.com/google-deepmind/formal-conjectures/pull/112) |
| [508](508.md) | A degree-dependent area estimate using two explicit interior regions. | No fixed-degree zero-area proof. · [Related PR #112](https://github.com/google-deepmind/formal-conjectures/pull/112) |
| [509](509.md) | A modular slope algorithm recovers all pairs from a given maximum. | Multiple inequivalent sign choices remain possible. · [Related PR #7865](https://github.com/google-deepmind/formal-conjectures/pull/7865) |
| [510](510.md) | Equivalent averaged first-passage criterion and sharp conditional rate. | No asymptotic for the actual average. · [Related PR #8250](https://github.com/google-deepmind/formal-conjectures/pull/8250) |

**Scope.** The quadratic [extended certificate](more.py) gives an upper bound of 0.134843597070 π using the conformal inputs in 507. Its calculation and the [second recovery algorithm](convergents.py) matched in two runs each. SymPy is needed. The propagation and general area arguments received an independent mathematical check. The Lean lemma concerns incomparability of distinct sorted triples with the same maximum, not their global uniqueness.

**Submission review.** Searched both upstreams including drafts. Prior third-party contributions #145 and [#1569](https://github.com/google-deepmind/formal-conjectures/pull/1569) address dynamics statements. #7865 introduced the Markov target and its computational variant. #8250 proves infinitely many record indices, not Shanks's asymptotic. These experiments and estimates do not settle the requested statements. No new standalone correction or verified formal proof link for either project identified.

[Angular estimates](angular.log) for 508 were reproduced twice using rational upper bounds. The conditional implication from area estimates at growing degrees to zero area at a fixed degree is unavailable. The [first CI attempt](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50649241402) did not close the equality case for 509. The revised proof uses antisymmetry directly.

[Order.lean](Order.lean) passed [CI 50649824765](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50649824765).

```
2026-12-20T16:27:52.5706332Z 'Batch091.incomparable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite091.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
