# Batch 101 · Local IDs 556–560

20 December 2026 · [Prior review](../100/README.md) · [Results](../../RESULTS.md)

Five partial results including 15-edit and 20-edit lower bounds for restricted Ramsey searches.

| ID | Evidence | Submission decision |
|---|---|---|
| [556](556.md) | Arbitrarily long spaced blocks of rough composites. | The prime tail question remains open. · [Related PR #7970](https://github.com/google-deepmind/formal-conjectures/pull/7970) |
| [557](557.md) | Excluded 340 cores with two unrestricted additional prime powers. | Does not cover all cores. |
| [558](558.md) | Fixed-modulus mimicry even at all prime powers. | Density zero cannot exclude a single zero. · [Related PR #3079](https://github.com/google-deepmind/formal-conjectures/pull/3079) |
| [559](559.md) | At least 15 edits from every circulant on 43 vertices. | No global upper bound. · [Related PR #7998](https://github.com/google-deepmind/formal-conjectures/pull/7998) |
| [560](560.md) | At least 20 edits to reach a different valid colouring from Paley 101. | No exact Ramsey value. · [Related PR #9580](https://github.com/google-deepmind/formal-conjectures/pull/9580) |

**Evidence.** The standalone Lean 4.34.1 checks cover only the arithmetic implications of the combinatorial inequalities in 559 and 560. The exhaustive searches and arguments supplying their hypotheses are separate. Neither placeholder answer is used. Work shared with four independent ChatGPT agents (thabit101, quasi101, tau101, five101, respectively 556–559) and replayed centrally.

**Submission audit.** Both upstream searches included closed and draft PRs. Third-party #7970 introduced the question, #8249 proves a criterion, #7998 was merged for a lower bound and #9580 is open for a lower bound. Closed unmerged #2555 and #3079 do not establish nonvanishing. No complete new contribution to either upstream. We checked 592 earlier evidence hashes and the 132 RESULTS entries including pre-001, with incremental PR review since 19:40 UTC. No wholesale reproof. AItoBit's [bibliographic #10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) for 406 remains open and non-draft. The [546 status candidate](../099/546-status.patch) still needs a human-written substantive description under the [upstream](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib](https://mathlib.org/contribute/index.html) conventions. No newer matching submission located.

[Cuts.lean](Cuts.lean) passed [CI 50673430759](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50673430759).

```
2026-12-20T20:04:59.6765240Z 'Batch101.circulant' depends on axioms: [propext, Quot.sound]
2026-12-20T20:04:59.6766586Z 'Batch101.paley' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite101.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
