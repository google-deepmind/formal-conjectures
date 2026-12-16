# Batch 013 · Green 43 and 44

16 December 2026 · [Previous](../012/README.md) · [Queue](../state.json) · [Index](../../index.csv)

| Local ID | Target | Result |
|---|---|---|
| [066](066.md) | Green 43, Alon–Peres | Partial. Few exchanges suffice and random half-sets tolerate deletions. The obstruction at 23 is finite. |
| [067](067.md) | Wider prime window, power bound | Partial. Polynomial criterion and an exhaustive search over 1,594,323 restricted choices at one size. |
| [068](068.md) | Wider prime window, linear bound | Partial. Simultaneous random-list bound and [integer moment inequalities](068-lean.md). |
| [069](069.md) | All exponents | Partial. Exact transfer between exponents, the square-root boundary and a projection estimate. |
| [070](070.md) | Green 44, half the classes | Known negative answer. Two witnesses, including a [standalone Lean refutation](070-lean.md) at N = 420,000. |

The [two source modules](https://github.com/google-deepmind/formal-conjectures/tree/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/GreensOpenProblems) matched the inventory. See the individual reports for attributions, failed approaches and next steps. The literature and PR checks are selective. No upstream submission was made. An existing [PR for Green 44](https://github.com/google-deepmind/formal-conjectures/pull/8125) addresses the known negative answer. The local verification uses a standalone representation. The other four questions remain unresolved here.

Run `lake build`, `sh batches/013/replay.sh` and `python3 check_index.py` from the root with Lean 4.16.0 and Python 3.10+. See [finite replay](../../checks/finite013.log) and the axiom records for [Incidence](../../checks/Incidence.json), [PrimeBlocks](../../checks/PrimeBlocks.json), [PrimeWitness](../../checks/PrimeWitness.json) and [Green44List](../../checks/Green44List.json). All 27 named checks passed. The combined replay log joins the prior suite and the new batch, run separately.

Next local IDs are 071–075, covering Green 45, 46, 47 and 50.
