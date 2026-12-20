# Batch 089 · Local IDs 496–500

20 December 2026 · [Prior review](../088/README.md) · [Results](../../RESULTS.md)

Five partial results including a delay estimate and a prime-power obstruction for the center of a magic square.

| ID | Evidence | Submission decision |
|---|---|---|
| [496](496.md) | Abelian orbit construction with generating return offsets. | The cube example obstructs this criterion. · [Related PR #9533](https://github.com/google-deepmind/formal-conjectures/pull/9533) |
| [497](497.md) | A matched cyclic interval guarantees a second edge set. | The interval need not exist. · [Related PR #5201](https://github.com/google-deepmind/formal-conjectures/pull/5201) |
| [498](498.md) | A logarithmically growing delay for almost all seeds by digit length. | The seed varies. · [Related PR #2415](https://github.com/google-deepmind/formal-conjectures/pull/2415) |
| [499](499.md) | A two-step overflow test and an orbit check through 3000. | No infinite avoidance certificate. · [Related PR #2415](https://github.com/google-deepmind/formal-conjectures/pull/2415) |
| [500](500.md) | The largest exact prime power P in the primitive center root PQ satisfies P² < 3Q². | Balanced products remain. · [Related PR #8128](https://github.com/google-deepmind/formal-conjectures/pull/8128) |

**Scope.** The Lean lemmas check the one-step tail criterion, transfer across a collision for two nonpalindromes and the specific equivalence between seeds 196 and 295. They settle neither question. The universal claim in 498 would contradict 499. The geometric bound in 500 was independently reviewed within this investigation. The experiment is bounded.

**Submission review.** Searched both upstreams including drafts. Other contributors' #9533 (open) and #6854 (merged) concern Babai's bound and cubic matchings respectively. #2415 introduced the Lychrel targets and #8128 (closed without merging) proposed restricted statements. No new complete solution, independent documentation fix or correction for openai/math identified. Rechecked AItoBit's [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) for 406, open, bibliographic and not a draft. The changes since 15:22 UTC include [#10825](https://github.com/google-deepmind/formal-conjectures/pull/10825) on word-representable graphs outside these targets. Compared all 532 earlier evidence hashes and all 128 answer IDs including pre-001 records. No reproof of unchanged entries. The [490 status proposal](../087/490.md) still lacks a human-written submission.

**Historical follow-up.** The two pre-001 Lean entries in [the earlier survey](../074/earlier.md) have distinct limitations. [209](../../Research/work-algebra/proof/README.md) reconstructs lukasimons' example and AItoBit's [#10579](https://github.com/google-deepmind/formal-conjectures/pull/10579) already covered the citation. [775](../../Research/VisiblyPushdown/README.md) lacks a checked correspondence to the upstream run relation, with [#10492](https://github.com/google-deepmind/formal-conjectures/pull/10492) already addressing the result. No new submission. The initial [Lean attempt](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50647414337) failed instance synthesis at the concrete pair. The corrected proof unfolds the predicate before deciding.

[Tail.lean](Tail.lean) passed [CI 50647963731](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50647963731).

```
2026-12-20T16:09:52.2129039Z 'Batch089.tail_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T16:09:52.2129919Z 'Batch089.collision' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T16:09:52.2130297Z 'Batch089.seed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite089.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
