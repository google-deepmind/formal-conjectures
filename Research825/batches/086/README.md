# Batch 086 · Local IDs 481–485

20 December 2026 · [Prior review](../085/README.md) · [Results](../../RESULTS.md)

Five partial results. The combined resultant and sign tests put all 182 eligible small polynomials above 7/6. The affine group family has exactly two possible orders.

| ID | Evidence | Submission decision |
|---|---|---|
| [481](481.md) | A sparse-interval estimate and a thinning obstruction. | The moment bound permits infinitely many exceptions. · [Related PR #9002](https://github.com/google-deepmind/formal-conjectures/pull/9002) |
| [482](482.md) | All 182 small reciprocal ternary survivors exceed 7/6. | No uniform argument for arbitrary degrees. · [Related PR #8109](https://github.com/google-deepmind/formal-conjectures/pull/8109) |
| [483](483.md) | Sharp bound for a family obtained from integral incidence blocks. | Arbitrary reciprocal polynomials remain. · [Related PR #8202](https://github.com/google-deepmind/formal-conjectures/pull/8202) |
| [484](484.md) | At least 30,778,209,746 prime factors if all are 11 modulo 12. | Mixed residue classes and unbounded factor counts remain. · [Related PR #91](https://github.com/google-deepmind/formal-conjectures/pull/91) |
| [485](485.md) | Only orders 30 and 1224 in the stated affine product family. | Other constructions could have unbounded orders. · [Related PR #8809](https://github.com/google-deepmind/formal-conjectures/pull/8809) |

**Scope of Lean.** The two reductions use the actual infimum in the upstream module, with a nonemptiness witness as an explicit parameter. On paper use the constant polynomial 2. At the sharp threshold the first lemma gives the exact pointwise obligation. The second isolates the quantifier over arbitrarily small positive errors. Lema's dependency check likewise left the degree-uniform estimate outstanding. The [extra determinant calculation](optimize.py) matched [its log](optimize.log) twice. It is not a Lean proof.

**Review of prior work.** Compared all 517 earlier evidence hashes and the 127 answer IDs in RESULTS with the register, including entries before 001. This integrity check did not reprove earlier work. Rechecked AItoBit's [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) for 406, open and non-draft, bibliographic only. The PR changes since 14:26 UTC in both repositories did not identify an eligible update. [#10973](https://github.com/google-deepmind/formal-conjectures/pull/10973) is about a later Rota entry. Undermind located Baishya's and De Medts–Maróti's papers on Leinster groups. 

**PR decisions.** Searched both upstream repositories across states including drafts by name and declaration. The third-party [#8202](https://github.com/google-deepmind/formal-conjectures/pull/8202) concerns related Salem statements. [#8109](https://github.com/google-deepmind/formal-conjectures/pull/8109) links restricted bounds. [#8301](https://github.com/google-deepmind/formal-conjectures/pull/8301) treats cyclic groups, and draft [#7660](https://github.com/google-deepmind/formal-conjectures/pull/7660) concerns solved statements. No new complete solution or independently verified upstream correction.

[Gap.lean](Gap.lean) elaborated both lemmas in [run 50641190828](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50641190828), each reporting only propext, Classical.choice and Quot.sound. The build failed its documentation lint. A module docstring was added and the [corrected job](https://github.com/AItoBit/Formal-Conjectures-825/commit/4cf681de4dd473752be0e339aa0a4807cec5a244) submitted. Until the rerun completes neither lemma counts as a clean build. See the subsequent batch for follow-up.

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite086.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
