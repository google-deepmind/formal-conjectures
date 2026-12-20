# Batch 105 · Local IDs 576–580

20 December 2026 · [Prior review](../104/README.md) · [Results](../../RESULTS.md)

One refuted formulation, two externally answered questions and two partial results.

| ID | Evidence | Submission decision |
|---|---|---|
| [576](576.md) | The canonical progression dominates all steps up to 512 at every eligible length. | Large steps and conditional inputs remain. · [Related PR #4434](https://github.com/google-deepmind/formal-conjectures/pull/4434) |
| [577](577.md) | A maximizer of step other than 24 exists at length six. | Third-party correction and competing draft already open. · [Related PR #5512](https://github.com/google-deepmind/formal-conjectures/pull/5512) |
| [578](578.md) | OpenAI proves complex Schanuel with independent external checks. | Existing personal PR concerns only one variable. Human review pending. · [Related PR #10179](https://github.com/google-deepmind/formal-conjectures/pull/10179) |
| [579](579.md) | One-hit reduction with simultaneous power substitutions and arbitrary composite prefixes. | No uniform prime hit. · [Related PR #163](https://github.com/google-deepmind/formal-conjectures/pull/163) |
| [580](580.md) | Qiyuan Gu reports a counterexample and supplies Lean sources. | Full proof replay and human review outstanding. · [Related PR #10642](https://github.com/google-deepmind/formal-conjectures/pull/10642) |

**Scope.** Six.lean proves an existential counterexample at length six using the actual upstream definitions. It does not depend on either conjecture and does not assert an exact supremum value. The original observation and the attainment approach appear in Deicyde's PR. Here a modular bound replaces the square-gap argument. It does not refute the corrected record-index variant. Agents rota104, row104 and rud104 investigated 578, 579 and 580 respectively. The external solutions were checked at source level, with independent third-party evidence noted where available.

**Retrospective and submission decisions.** All-state PR searches on both upstreams included drafts. [#5512](https://github.com/google-deepmind/formal-conjectures/pull/5512) and [draft #10568](https://github.com/google-deepmind/formal-conjectures/pull/10568) are third-party corrections. AItoBit's [merged #10179](https://github.com/google-deepmind/formal-conjectures/pull/10179) concerns only the one-variable equivalence. Third-party #10394 concerns Tarski. The [MIT report](https://math.mit.edu/~drew/schanuel/) also covers the challenges related to 417 and 463. Those were already external-positive. The earlier 346 affine argument is extended at 579. Third-party #163 states Hypothesis H, and #10642 addresses special cases of Scholz's inequality. No duplicate or independent OpenAI contribution identified.

The proposed status changes for [578](578-status.patch) and [580](580-status.patch) preserve the inventory. The second negates the entire quantified question as specified by [CONTRIBUTING](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md). The papers and external Lean sources require substantive human assessment and [human-written descriptions](https://mathlib.org/contribute/index.html). No such descriptions were available. No registry submission.

[CI 50680987708](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50680987708) built both proposed statement changes. This only tests the edited modules, not the external proofs.

[Six.lean](Six.lean) passed [CI 50680720960](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50680720960).

```
2026-12-20T21:18:23.6147361Z 'Batch105.residue' depends on axioms: [propext]
2026-12-20T21:18:23.6148016Z 'Batch105.count' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T21:18:23.6148469Z 'Batch105.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T21:18:23.6148946Z 'Batch105.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite105.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and e93ae72c224b7bcab07254724846a14fb5a1ee9e. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
