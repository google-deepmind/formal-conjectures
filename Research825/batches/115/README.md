# Batch 115 · Local IDs 626–630

21 December 2026 · [Prior review](../114/README.md) · [Results](../../RESULTS.md)

One external negative answer for weak F-regularity, two external affirmative answers from a joint independence theorem, and partial topology and colouring results.

| ID | Evidence | Submission decision |
|---|---|---|
| [626](626.md) | External localization counterexample by Kobayashi and AI coauthors. | Peer review pending and full Lean transport not checked here. Related PR concerns Brenner–Monsky. · [Related PR #10897](https://github.com/google-deepmind/formal-conjectures/pull/10897) |
| [627](627.md) | Uniform obstruction for neighbourhood traces. | No exclusion of all filters or counterexample. · [Related PR #1777](https://github.com/google-deepmind/formal-conjectures/pull/1777) |
| [628](628.md) | Hall gluing criterion and sharp obstruction to a palette permutation. | Complete-graph work is separate. Arbitrary graphs remain. · [Related PR #8812](https://github.com/google-deepmind/formal-conjectures/pull/8812) |
| [629](629.md) | OpenAI joint independence gives transcendence of the sum. | The linked disjunction is weaker. Joint status change needs human review. · [Related PR #6026](https://github.com/google-deepmind/formal-conjectures/pull/6026) |
| [630](630.md) | OpenAI joint independence gives transcendence of the product. | Same source and submission decision as 629. · [Related PR #6026](https://github.com/google-deepmind/formal-conjectures/pull/6026) |

**Scope.** Run sh replay.sh with Python 3.11. ChatGPT agents smallcm and snake9 contributed to 626–628. The computations for 626 establish finite ranks. The model in 627 tests only the incidence argument. The obstruction in 628 applies to a relabelling strategy. The two real transcendence claims follow from the same external OpenAI result. The numerical bounds are independent checks of finitely many relations.

**Submission review.** Searched both upstreams including drafts. See [the review record](submission-review.md) for two potential status changes requiring human review, attribution and issue linkage. The complete-graph PRs for 628 and the older disjunction for 629–630 have different scopes. AItoBit did not submit or amend any of them. No openai/math defect was identified.

[Endpoint.lean](Endpoint.lean) passed [CI 50697429974](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50697429974). The argument takes the exact joint independence statement as an input. An initial run for the alternative transfer failed to specialize subset_adjoin. The explicit base and generating set are used in the revision.

```
2026-12-21T00:00:33.6126220Z 'Batch115.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Source refresh.** Compared all eleven Wikipedia modules used for 113–115 with [upstream cfd863ef](https://github.com/google-deepmind/formal-conjectures/tree/cfd863ef8e52b449273680d89e943c8f12f95648/FormalConjectures/Wikipedia) after the branch advanced. The module texts still agreed after trimming trailing whitespace. Lean jobs used the pinned revision in the header audit.

[Transfer.lean](Transfer.lean) passed [CI 50698046492](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50698046492).

```
2026-12-21T00:05:23.8798107Z 'Batch115.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-21T00:05:23.8798760Z 'Batch115.both' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite115.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and d1f24e8a56277eeeba6224a1bca763a4774d2f7a. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
