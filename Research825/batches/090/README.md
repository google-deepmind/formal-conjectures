# Batch 090 · Local IDs 501–505

20 December 2026 · [Prior review](../089/README.md) · [Results](../../RESULTS.md)

Five partial results, including a parity refinement of a spread bound and a quantitative odd-degree radial cutoff.

| ID | Evidence | Submission decision |
|---|---|---|
| [501](501.md) | An additive grid determinant gives a stronger spread bound for odd roots. | Large spreads survive. · [Related PR #3578](https://github.com/google-deepmind/formal-conjectures/pull/3578) |
| [502](502.md) | Logarithmic Hamming separation of parity trajectories. | Infinite admissibility is undecided. · [Related PR #9602](https://github.com/google-deepmind/formal-conjectures/pull/9602) |
| [503](503.md) | Nested interval-grid criterion with two finite tests. | Uniform connectivity across scales is missing. · [Related PR #112](https://github.com/google-deepmind/formal-conjectures/pull/112) |
| [504](504.md) | Rotation quotient and asymptotic expansion on one ray. | No transverse neighborhood control. · [Related PR #112](https://github.com/google-deepmind/formal-conjectures/pull/112) |
| [505](505.md) | Prime-period centers at the boundary and effective tip brackets. | Possible nonhyperbolic interior remains. · [Related PR #145](https://github.com/google-deepmind/formal-conjectures/pull/145) |

**Scope.** [The second interval test](tangency.py) independently brackets the tangency used in 504 through selected degrees up to 1001. The rate proof and 505 received an independent mathematical check during this investigation. The Lean lemma concerns only fixed points and the strict multiplier inequality. The replay for 505 needs SymPy.

**Submission review.** Searched both upstreams and included drafts. The links are third-party contributions. #3578 added the cube question. [#8128](https://github.com/google-deepmind/formal-conjectures/pull/8128) concerns related variants. The open #9602 by synsis concerns the Flatto–Lagarias–Pollington bound, not absence of Z-numbers. #112 and #145 introduced the dynamics questions. [#1569](https://github.com/google-deepmind/formal-conjectures/pull/1569) corrected an exponent restriction. No independent complete solution, reference correction or openai/math change identified. The literature search continued through direct sources after the Undermind quota was reached.

[Fixed.lean](Fixed.lean) passed [CI 50648550122](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50648550122).

```
2026-12-20T16:16:36.1785239Z 'Batch090.fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite090.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
