# Batch 084 · Local IDs 470–474

20 December 2026 · [Prior review](../083/README.md) · [Results](../../RESULTS.md)

Fang and Bell refute the two-sided Jacobson statement. The released OpenAI Kakeya result covers n ≥ 2. Three questions remain partial, including a computer-assisted period bound of 176,251 for nontrivial Juggler cycles.

| ID | Evidence | Submission decision |
|---|---|---|
| [470](470.md) | A scaled approximation criterion and exact exclusions through denominator 10^400. | Finite exclusions only. Prior PR concerns naming. · [Related PR #5726](https://github.com/google-deepmind/formal-conjectures/pull/5726) |
| [471](471.md) | Solved the case affine in the second variable and obstructed a family of plane projections. | The dimension-three construction does not settle dimension two. · [Related PR #4474](https://github.com/google-deepmind/formal-conjectures/pull/4474) |
| [472](472.md) | Fang and Bell give a two-sided Noetherian counterexample. | Status proposal on fork. The linked PR addresses one side. · [Related PR #9515](https://github.com/google-deepmind/formal-conjectures/pull/9515) |
| [473](473.md) | Strict descent through 32 million and a lower bound of 176,251 steps for a nontrivial cycle. | No uniform descent proof. Linked PR introduced the problem. · [Related PR #1759](https://github.com/google-deepmind/formal-conjectures/pull/1759) |
| [474](474.md) | OpenAI covers n ≥ 2 and the existing dimension-one theorem completes the transfer. | Fork status proposal. Linked proof covers dimension one. · [Related PR #10178](https://github.com/google-deepmind/formal-conjectures/pull/10178) |

[Centered.lean](Centered.lean) passed [CI 50635314960](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50635314960). Both center and transfer have only propext, Classical.choice and Quot.sound in their axiom lists. Transfer assumes the external theorem and uses the existing dimension-one proof. It does not import the OpenAI development. For 473 the exact finite checks need g++ with GMP. [The larger run](473.md#extension-to-32-million-starts-and-period-176251) was performed separately. [Python cross-check](crosscheck.py) also checked each block's endpoints and 1,000 seeded samples per block against its reported maximum. This small independent check does not establish maximality. Lean addresses the abstract descent criterion.

**Fork only.** Two independent bibliographic and status proposals, [Jacobson](https://github.com/AItoBit/formal-conjectures/commit/cd5b2335d5d17c1a4819fd9aea6dde031698965e) and [Kakeya](https://github.com/AItoBit/formal-conjectures/commit/0788eef735e294d90957ece5fd8677cc4475a9ef). They preserve the upstream statement repository's proof placeholders and are excluded from the Lean proof count. Both files matched the inputs of the successful [combined module build](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50635659345). 

Searched both upstream repositories across PR states including drafts by name and by the Fang–Bell identifier. The third-party one-sided [#10785](https://github.com/google-deepmind/formal-conjectures/pull/10785) and [#9515](https://github.com/google-deepmind/formal-conjectures/pull/9515) do not cover the new two-sided result. AItoBit's [#10178](https://github.com/google-deepmind/formal-conjectures/pull/10178) was merged and [#10197](https://github.com/google-deepmind/formal-conjectures/pull/10197) closed unmerged. [#9512](https://github.com/google-deepmind/formal-conjectures/pull/9512) concerns dimension two. See also issues [#131](https://github.com/google-deepmind/formal-conjectures/issues/131) and [#1799](https://github.com/google-deepmind/formal-conjectures/issues/1799). No substantive human-written PR descriptions available under [upstream](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib](https://mathlib.org/contribute/index.html) conventions. A pending registry submission cannot be excluded. No verified change to openai/math identified.

[Descent.lean](Descent.lean) passed [CI 50635941238](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50635941238). The audited workflow input matched the saved file.

```
2026-12-20T14:18:02.2711127Z 'Batch084.even_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T14:18:02.2711935Z 'Batch084.odd_descent_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite084.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and ecc6eb8fff91580c0a16ad135adae1d1323b2c35. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
