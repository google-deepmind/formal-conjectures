# Batch 094 · Local IDs 521–525

20 December 2026 · [Prior review](../093/README.md) · [Results](../../RESULTS.md)

Five partial results, including a one-sided reduction under RH and a sharp dilation certificate for one polygonal worm.

| ID | Evidence | Submission decision |
|---|---|---|
| [521](521.md) | A countable moment criterion with a finite-truncation obstruction. | Moment limits remain unknown. · [Related PR #8057](https://github.com/google-deepmind/formal-conjectures/pull/8057) |
| [522](522.md) | Lower bounds on positive rational intervals suffice under RH. | No such general lower bounds proved. · [Related PR #8057](https://github.com/google-deepmind/formal-conjectures/pull/8057) |
| [523](523.md) | Periodic approximation with explicit loss and converging upper certificates. | No matching lower bound. · [Related PR #10789](https://github.com/google-deepmind/formal-conjectures/pull/10789) |
| [524](524.md) | Exact optimal dilation of Keller’s shape for a specific worm. | No optimization over all covers. · [Related PR #9047](https://github.com/google-deepmind/formal-conjectures/pull/9047) |
| [525](525.md) | Compactness under two tail restrictions and exact specialization gaps. | No uniform bound for arbitrary sequences. · [Related PR #9454](https://github.com/google-deepmind/formal-conjectures/pull/9454) |

**Scope.** The proof in [522](522.md) uses Montgomery's squared-sinc theorem under RH. It recovers the full interval prediction from lower bounds that remain open. The Lean test only specializes the interval formula assumed as a hypothesis. In particular no open declaration is invoked to establish a limit. The [524 certificate](524.py) gives both a necessary scale and a matching placement for one worm and one shape. It proves no unrestricted optimal area. The remaining advances are on paper with exact model checks.

**PR audit.** Both upstream searches included drafts. The links in the table are third-party contributions. #8057 introduced the pair-correlation statements. [#10789](https://github.com/google-deepmind/formal-conjectures/pull/10789) linked proofs of earlier worm bounds. [#10512](https://github.com/google-deepmind/formal-conjectures/pull/10512) on a symmetric kite was closed unmerged. Open #9047 concerns Keller's bounds, and a reflection argument cannot transfer the upper bound to direct motions. No independent replay here of the recent full-cover certificates by Tanaka or Blanco Gómez. [#10843](https://github.com/google-deepmind/formal-conjectures/pull/10843) links the Smyth formula and open #9454 concerns Lawton, both distinct from closedness. No complete submission for either upstream, and no new reason to edit an existing PR after the [prior audit](../092/README.md).

[The existing review of #9047](https://github.com/google-deepmind/formal-conjectures/pull/9047#pullrequestreview-6170139426) already raises the determinant issue. [The maintainer's reply on #10512](https://github.com/google-deepmind/formal-conjectures/pull/10512#issuecomment-7732968259) explains why a standalone improved bound is outside scope. The 524 test includes a reflected placement with positive clearance and a uniform obstruction under perturbation. No duplicate comment or submission.

The [first interval run](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50652679390) failed on simplification of nonzero singleton intervals and is excluded. The revised proof removes the indicator before simplifying the integral.

[Intervals.lean](Intervals.lean) passed [CI 50653301429](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50653301429).

```
2026-12-20T17:00:12.6918519Z 'Batch094.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T17:00:12.6920886Z 'Batch094.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T17:00:12.6921355Z 'Batch094.singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite094.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
