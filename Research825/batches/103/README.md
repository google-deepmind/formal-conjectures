# Batch 103 · Local IDs 566–570

20 December 2026 · [Prior review](../102/README.md) · [Results](../../RESULTS.md)

Five externally sourced affirmative answers and a separate update for ID 301.

| ID | Evidence | Submission decision |
|---|---|---|
| [566](566.md) | Anonymous Lean development and matching adapter for perfect fields. | Independent adapter replay pending here. · [Related PR #5404](https://github.com/google-deepmind/formal-conjectures/pull/5404) |
| [567](567.md) | OpenAI proves irrationality at seven. Independent finite denominator exclusion. | Tracked in issue #10691. · [Related PR #147](https://github.com/google-deepmind/formal-conjectures/pull/147) |
| [568](568.md) | OpenAI proves irrationality at nine. Separate obstruction for eta approximants. | Tracked in issue #10691. · [Related PR #147](https://github.com/google-deepmind/formal-conjectures/pull/147) |
| [569](569.md) | OpenAI proves irrationality at eleven. Separate weight-twelve test. | Tracked in issue #10691. · [Related PR #147](https://github.com/google-deepmind/formal-conjectures/pull/147) |
| [570](570.md) | OpenAI covers all indices 2n+1 with n ≥ 1. Independent height constraint. | Tracked in issue #10691. · [Related PR #147](https://github.com/google-deepmind/formal-conjectures/pull/147) |

**Scope.** The [source audit](external.md) traces the OpenAI results for 567–570 and independent Comparator reports by Andrew Sutherland. For 566 the anonymous Lean development and the later statement adapter have different verification histories. [301](301.md) revisits Zagier's formula outside the five current IDs. The new status labels credit external work. We did not independently rebuild those proofs.

**Local checks.** The five theorems in Odd.lean prove a conditional transfer from algebraic independence of a real family together with its identification in ℂ at indices 2(m+1)+1. They include the cases 7, 9 and 11. The analytic input is a hypothesis. The chart experiment, denominator arguments and height tests are separate from that file. ChatGPT agents quasi101, thabit101, five101 and tau101 contributed to the investigations of 566 through 569 respectively.

**Submission audit.** Both upstreams searched, including drafts and closed PRs. The third-party statement PRs below are distinct from the proofs. [Draft #5459](https://github.com/google-deepmind/formal-conjectures/pull/5459) asks about stronger blowup variants, #10140 concerns imperfect fields, #9463 concerns ζ(3), #8397 the infinite set and #6517 ζ(5). GurdjieffTrader's [issue #10691](https://github.com/google-deepmind/formal-conjectures/issues/10691) tracks the OpenAI results. It is not a PR. OpenAI already hosts those proofs. AItoBit's [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) is still an open, non-draft bibliography update for 406.

The [566](566-status.patch) and [567–570](567-570-status.patch) patches are proposals to cite results and update categories. They do not add formal_proof attributes. No accepted Palomar record confirmed for 566. Ordinary status updates can be made without those attributes. No human-written substantive submission text was available under the [project](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib](https://mathlib.org/contribute/index.html) conventions. Recheck the issue, pending registry entries and PRs before submission.

Both patches passed [CI 50674580390](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50674580390) on upstream eba4bb65 with lake --wfail build for the two affected modules. This checks status edits and documentation, not the proofs behind them.

[Odd.lean](Odd.lean) passed [CI 50674059245](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50674059245).

```
2026-12-20T20:14:22.1643566Z 'Batch103.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T20:14:22.1644308Z 'Batch103.odd' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T20:14:22.1645199Z 'Batch103.seven' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T20:14:22.1645693Z 'Batch103.nine' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T20:14:22.1646187Z 'Batch103.eleven' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite103.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
