# Batch 100 · Local IDs 551–555

20 December 2026 · [Prior review](../099/README.md) · [Results](../../RESULTS.md)

Five partial results including a sign decomposition and a bound on passing bases for semiprime Euclid numbers.

| ID | Evidence | Submission decision |
|---|---|---|
| [551](551.md) | Sign decomposition and complete classification of 358 values including 341 composites. | Splitting the union proves neither infinitude. · [Related PR #8057](https://github.com/google-deepmind/formal-conjectures/pull/8057) |
| [552](552.md) | Sharper bound for passing bases at semiprime Euclid numbers. | Conditional on a factorization. · [Related PR #8057](https://github.com/google-deepmind/formal-conjectures/pull/8057) |
| [553](553.md) | Restrictions on divisors surviving the small Euler tests. | No unbounded family of hits. · [Related PR #8057](https://github.com/google-deepmind/formal-conjectures/pull/8057) |
| [554](554.md) | Weighted intersection constraint after partial matching. | No uniform asymptotic estimate. · [Related PR #10649](https://github.com/google-deepmind/formal-conjectures/pull/10649) |
| [555](555.md) | Weighted sieve with at most three prime factors. | Cannot force one prime factor. · [Related PR #8249](https://github.com/google-deepmind/formal-conjectures/pull/8249) |

**Scope.** The sign decomposition relates the exact three catalog propositions. It does not decide any of them. The estimates for 552, 554 and 555 are on paper, with exact finite checks. No asymptotic conclusion is inferred from sampled data. The [099 report](../099/README.md) now distinguishes the rebuilt four-pair dependencies from the cached Mathlib files. We compared both definitions in Combined.lean verbatim with the pinned live file and checked that the proof body from Transfer.lean is unchanged. The combined build and the upstream bridge build use separate environments.

**Submission audit.** Searched both upstreams for the three modules, primorial, Proth, Property B and Erdős–Lovász, including drafts and closed PRs. The related merged changes are by third parties. #8057 introduced the questions, #10649 proves two initial values, #8249 proves a criterion and [#8160](https://github.com/google-deepmind/formal-conjectures/pull/8160) concerns the OEIS asymptotic question. No verified resolution of these five questions or qualifying openai/math submission identified. No human-written substantive PR description supplied under the [upstream](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib](https://mathlib.org/contribute/index.html) conventions. Rechecked AItoBit's [bibliographic #10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) for 406, open and non-draft. No change needed. Earlier decisions retained where evidence has not changed.

[Split.lean](Split.lean) passed [CI 50670628255](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50670628255).

```
2026-12-20T19:41:19.4508713Z 'Batch100.split' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite100.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
