# Batch 113 · Local IDs 616–620

21 December 2026 · [Prior review](../112/README.md) · [Results](../../RESULTS.md)

A reported external Lean proof for Sumner's conjecture, obstructions to short Stern searches, local solubility for three cubes and two exclusions for (2,5)-perfect numbers.

| ID | Evidence | Submission decision |
|---|---|---|
| [616](616.md) | CRT and Linnik give arbitrarily long initial witness gaps. | No conclusion on finiteness. · [Related PR #10180](https://github.com/google-deepmind/formal-conjectures/pull/10180) |
| [617](617.md) | Eight exceptions through two million and a mod-3 reduction. | No tail bound or new example. · [Related PR #10180](https://github.com/google-deepmind/formal-conjectures/pull/10180) |
| [618](618.md) | External Lean solution reported by rafajero, pending independent review. | Sharpness proposal only. No local replay of the full solution. · [Related PR #9495](https://github.com/google-deepmind/formal-conjectures/pull/9495) |
| [619](619.md) | All finite moduli and three Lean lemmas for integer families. | Global integral construction missing. Related work concerns rationals. · [Related PR #3150](https://github.com/google-deepmind/formal-conjectures/pull/3150) |
| [620](620.md) | Two exclusions using the exact 2-part of the first divisor sum. | General odd supports remain. Related proposal has a different multiplier. · [Related PR #10496](https://github.com/google-deepmind/formal-conjectures/pull/10496) |

**Scope.** Run sh replay.sh with Python 3.11. ChatGPT agents snake9 and smallcm contributed to 618 and 620. The only fresh Lean checks are the three lemmas below for 619. The affirmative entry for 618 credits rafajero and collaborators, pending independent proof replay and statement review. No new complete solution is claimed.

**Submission review.** Searched both upstreams including drafts. The merged AItoBit [#10180](https://github.com/google-deepmind/formal-conjectures/pull/10180) distinguishes two eventual statements. No new proposal for Stern finiteness follows. The external Sumner proof needs an independent bridge and human review before proposing a status change under the [contribution rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [AI conventions](https://mathlib.org/contribute/index.html). No correction to openai/math identified.

**Earlier work.** Verified 652 previous evidence hashes against the register and checked the proposed-answer list, including pre-batch entries. For 406 and 584 AItoBit's references [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) and [#10984](https://github.com/google-deepmind/formal-conjectures/pull/10984) are open and non-draft. For 209 AItoBit's bibliographic [#10579](https://github.com/google-deepmind/formal-conjectures/pull/10579) merged. For 707 AItoBit's bound [#10951](https://github.com/google-deepmind/formal-conjectures/pull/10951) remains open. Third-party [#9398](https://github.com/google-deepmind/formal-conjectures/pull/9398) for 006 is an open reference and [#10492](https://github.com/google-deepmind/formal-conjectures/pull/10492) for 775 an open proof proposal. No duplicate or edit warranted.

[Cubes.lean](Cubes.lean) passed [CI 50695853923](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50695853923).

```
2026-12-20T23:44:59.5201124Z 'Batch113.scale' depends on axioms: [propext]
2026-12-20T23:44:59.5201884Z 'Batch113.family' depends on axioms: [propext, Quot.sound]
2026-12-20T23:44:59.5202841Z 'Batch113.unbounded_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite113.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and d1f24e8a56277eeeba6224a1bca763a4774d2f7a. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
