# Batch 009 · Green 32, 33, 36 and 37

15 December 2026 · [Previous](../008/README.md) · [Queue](../state.json) · [Index](../../index.csv)

| Local ID | Result | Scope |
|---|---|---|
| [046](046.md) | Partial | Necessary short affine relations for a large counterexample and finite failure for the canonical logarithmic sequence through 2¹⁴² |
| [047](047.md) | Partial | A cyclic two-sum basis of size k ≥ 7 requires 2q ≤ k². The limiting ratio remains undecided. |
| [048](048.md) | External negative | Negating the second family converts Green's condition to the simultaneous double product condition. |
| [049](049.md) | External negative | The matrix exponent bound excludes every tolerance below 2/21 for n ≥ 2. |
| [050](050.md) | Written algorithmic answer | Exact minimum at each input, with a recurrence for long progressions at fixed N and a [standalone Lean minimum](050-lean.md) |

The two negative rows are distinct statements of the same obstruction. [PR 8291](https://github.com/google-deepmind/formal-conjectures/pull/8291) already gives both answers. The proof relies on CKSU Theorem 4.4 and OpenAI's November 24 exponent theorem. The latter was not rebuilt locally. The answer for 050 addresses the literal value question. It does not settle the asymptotic questions in 051–053 or claim priority over earlier compression algorithms.

## Checks and boundaries

We compared the catalog with the [upstream files](https://github.com/google-deepmind/formal-conjectures/tree/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/GreensOpenProblems) and reviewed primary sources and PRs. A temporary Undermind quota blocked that search channel. The literature search is not exhaustive. No duplicate or incomplete upstream submission was made.

From the project root, run `lake build`, `python3 check_index.py` and `sh verify.sh`. The [standard replay](../../checks/replay.log) contains the [batch Python checks](../../checks/finite009.log), also available via `sh batches/009/replay.sh`. Run `sh batches/009/extra.sh` for the [Lean examples](../../checks/eval009.log), [C++ sweep](../../checks/period009.log) and comparison of all six common offset tables. Use Lean 4.16.0, Python 3.10+ and a C++17 compiler.

The [two transfer and arithmetic checks](../../checks/DoubleProduct.json) and [seven list-search checks](../../checks/APMinimum.json) cover only the named standalone declarations. The Lean scan was changed to a tail-recursive accumulator after the initial full-project replay started. The final source was rebuilt, audited and evaluated separately. No end-to-end upstream Mathlib proof is claimed. The next local IDs are 051–055.
