# Batch 096 · Local IDs 531–535

20 December 2026 · [Prior review](../095/README.md) · [Results](../../RESULTS.md)

A collision criterion for decimal normality, a short-window obstruction near squares and a bound on exceptional windows. All five targets remain open here.

| ID | Evidence | Submission decision |
|---|---|---|
| [531](531.md) | Sufficient collision estimate and 100004 certified decimal places. | No asymptotic collision bound. · [Related PR #5752](https://github.com/google-deepmind/formal-conjectures/pull/5752) |
| [532](532.md) | Simultaneous logarithmic exclusion windows on both sides of squares. | The required interval grows linearly. · [Related PR #9002](https://github.com/google-deepmind/formal-conjectures/pull/9002) |
| [533](533.md) | A restricted divisor test with 119 misses through 5000. | Restricted misses admit other offsets. · [Related PR #8542](https://github.com/google-deepmind/formal-conjectures/pull/8542) |
| [534](534.md) | Reindexing the two halves by consecutive cells. | Occupancy is still required. · [Related PR #4143](https://github.com/google-deepmind/formal-conjectures/pull/4143) |
| [535](535.md) | Prime-rich windows with a quantified exceptional set. | Infinitely many failures still possible. · [Related PR #9193](https://github.com/google-deepmind/formal-conjectures/pull/9193) |

**Scope.** The collision estimate for π is a sufficient condition. The CRT-free construction in 532 blocks both halves only within a small distance of the square. In 533 a failed square-offset test is never treated as an empty interval. In 534 Lean verifies the reindexing alone. The bound in 535 uses Matomäki's lemma and permits infinitely many exceptions.

**PR audit.** Searched both upstream repositories across states including drafts. Third-party [#3926](https://github.com/google-deepmind/formal-conjectures/pull/3926) and #5752 supply the π context. Third-party #8542 treats a conditional implication, #4143 a Brocard consequence. [#9002](https://github.com/google-deepmind/formal-conjectures/pull/9002) and [#9193](https://github.com/google-deepmind/formal-conjectures/pull/9193) already handle the Ferreira issue. The evidence register and RESULTS were reconciled again, retaining the [095 audit](../095/README.md) for unchanged work. No new solution, necessary bibliographic correction or independently human-reviewed substantive submission identified for either upstream.

[Cells.lean](Cells.lean) passed [CI 50661508506](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50661508506).

```
2026-12-20T18:17:28.5789326Z 'Batch096.even_edge' depends on axioms: [propext, Quot.sound]
2026-12-20T18:17:28.5799924Z 'Batch096.odd_edge' depends on axioms: [propext, Quot.sound]
2026-12-20T18:17:28.5800774Z 'Batch096.left_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T18:17:28.5801671Z 'Batch096.right_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T18:17:28.5802574Z 'Batch096.cells_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite096.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
