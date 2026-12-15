# Batch 007 · Green 27, 28, 29 and 31

[Previous batch](../006/README.md) · [Queue](../state.json) · [Inventory](../../index.csv)

All five entries remain partial. Local IDs distinguish two different questions in Green 27 and separate the subsequence version of Green 31 from the eventual version.

| ID | Target | Progress | First missing step |
|---|---|---|---|
| [036](036.md) | Green 27, equivalent | Determinant bound with modular nullity and 88 affine classes of minimizers through prime 31 | Close the gap between the known scales before seeking a ratio of one |
| [037](037.md) | Green 27, upper bound | Double sumsets containing any eligible set have size at least quadratic in log p up to a constant | Control sparse selections or unrestricted constructions |
| [038](038.md) | Green 28 | A mirrored prefix and two Galois criteria force fairness. Independent modular exclusion through width 38 | Control asymmetric cases with several root orbits and unbounded width |
| [039](039.md) | Green 29 | Dilation gives exponent 16 for products of discrete Heisenberg balls. Any universal exponent is at least log₂ 3 | Replace the dilation argument for arbitrary groups |
| [040](040.md) | Green 31, lower | A cyclic gap estimate gives fixed excess on a subsequence. An explicit example has 252 marks in 60,062 sites | Force unbounded excess |

## Evidence

We compared the [pinned declarations](../../catalog/GreensOpenProblems/README.md) with [upstream](https://github.com/google-deepmind/formal-conjectures/tree/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/GreensOpenProblems) and reviewed relevant literature and pull requests. The notes distinguish external claims from local arguments. Bibliographic searches and dependency checks guide the review. They do not establish completeness or novelty. No matching complete contribution was verified for submission.

- Run `lake build` and `python3 check_index.py` at project root. [Mirror](../../checks/Mirror.json) and [SidonCut](../../checks/SidonCut.json) cover five standalone declarations in Lean 4.16.0, using at most the standard axioms propext, Quot.sound and Classical.choice. Neither module imports the upstream project. No full Mathlib target was built.
- Run `sh verify.sh` for the [standard checks](../../checks/replay.log), including the exact searches in this batch through width 27. To repeat only this batch use `sh batches/007/replay.sh`. Python 3.10+ and a C++17 compiler supporting the GCC bit-count builtins suffice.
- Run `DICE_LIMIT=38 sh batches/007/replay.sh` for the longer modular calculation. The [extended log](../../checks/extended007.log) gives cumulative counts for each successful prime and degree cutoff, with per-width candidate counts. The direct cross-check stops at 27. The longer calculation uses recursion and the same elimination steps. The external degree-66 verification cited in 038 was not rerun.

The next queue entries are 041–045. No status in this batch asserts a complete solution.
