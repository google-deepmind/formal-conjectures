# Batch 118 · Local IDs 641–645

21 December 2026 · [Prior review](../117/README.md) · [Results](../../RESULTS.md)

Three reported external positive answers and two partial results. The latter include an exact denominator exclusion for Euler–Gompertz and a sufficient packing criterion for Tuza.

| ID | Evidence | Submission decision |
|---|---|---|
| [641](641.md) | Deduction from complex Schanuel for sin(e), with a Lean transfer lemma. | Exponential premise not formally discharged here. |
| [642](642.md) | Catalan as the first positive even beta value in recent preprints. | Prior PR addresses irrationality. Period dependencies await audit. · [Related PR #7737](https://github.com/google-deepmind/formal-conjectures/pull/7737) |
| [643](643.md) | Two-sided Laguerre certificate excludes rational denominators through 10⁴⁸. | Finite bound and an external disjunction leave transcendence open. · [Related PR #9476](https://github.com/google-deepmind/formal-conjectures/pull/9476) |
| [644](644.md) | Li Xiang's singleton criterion plus the separate half argument. | External formal dependencies not replayed. Original entry already merged. · [Related PR #147](https://github.com/google-deepmind/formal-conjectures/pull/147) |
| [645](645.md) | Two sufficient criteria without four-cliques and exhaustive tests through order eight. | Defects remain. The merged proof link concerns Haxell's weaker bound. · [Related PR #10798](https://github.com/google-deepmind/formal-conjectures/pull/10798) |

**Scope.** The sine transfer is conditional on transcendence of the corresponding complex exponential. For 642 and 644 the reports identify the precise preprint claims, with no independent replay of their period-theoretic inputs. The arithmetic for 641–643 uses [support.py](support.py), [tower.py](../117/tower.py) and [bounds.py](../116/bounds.py). Run sh replay.sh with Python 3.11 and assertions enabled. ChatGPT agents gamma and review116 contributed the notes and experiments for 644 and 645 respectively.

**Submission review.** Searched both upstreams including drafts by name, file and related terminology. The third-party contributions below differ in scope from the targets. No complete new formal proof, verified OpenAI correction or human-reviewed status change ready for submission under the [contribution process](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib conventions](https://mathlib.org/contribute/index.html). Earlier [PR review](../116/README.md) still applies. AItoBit's citation [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) was rechecked as open and non-draft.

**Audit.** The [first run](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50707354059) rejected an unused alternative tactic under warnings-as-errors. The redundant branch was removed. For Tuza a second allocation test covers all 45 initial pruning exceptions and was tested through eight vertices up to isomorphism. Balanced tripartite graphs expose a limitation for larger orders.

## Lean reproducibility across these three batches

The embedded Check.lean sources were compared with the batch files after removing workflow indentation. Each workflow uses upstream commit 280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6. These jobs check the displayed declarations and their dependencies. The import of an upstream problem statement containing a placeholder is not evidence for the statement. The axiom reports for the derived lemmas are the relevant check.

| Local IDs | Workflow at build commit | Source | Hypotheses still required |
|---|---|---|---|
| 631–635 | [116](https://github.com/AItoBit/Formal-Conjectures-825/blob/19daea722e39a4efdc35c5248bdf71261993f469/.github/workflows/verify-116.yml) | [Joint.lean](../116/Joint.lean) | Joint independence for the five projections. Power injectivity is unconditional. |
| 636–639 | [117](https://github.com/AItoBit/Formal-Conjectures-825/blob/7c1879f6eba5d84393c3a07d5c6c38a727cd0f5e/.github/workflows/verify-117.yml) | [Tower.lean](../117/Tower.lean) | Complex Schanuel for the external induction and local conjunction. |
| 641 | [118](https://github.com/AItoBit/Formal-Conjectures-825/blob/2c360505f1bfd85206c3519a395801fa7f8ddd42/.github/workflows/verify-118.yml) | [Sine.lean](../118/Sine.lean) | Transcendence of the corresponding complex exponential. |

ID 640 and IDs 642–645 have no local Lean result in these builds.

[Sine.lean](Sine.lean) passed [CI 50707972253](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50707972253).

```
2026-12-21T01:36:08.8563554Z 'Batch118.sine_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-21T01:36:08.8564177Z 'Batch118.at_e' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite118.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and 280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
