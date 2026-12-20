# Batch 104 · Local IDs 571–575

20 December 2026 · [Prior review](../103/README.md) · [Results](../../RESULTS.md)

Two external affirmative answers and three partial results.

| ID | Evidence | Submission decision |
|---|---|---|
| [571](571.md) | OpenAI transcendence theorem. Separate degree-four exclusion through height 10^40. | Same source as 567–570. Human review pending. · [Related PR #147](https://github.com/google-deepmind/formal-conjectures/pull/147) |
| [572](572.md) | Sharp row repair cost for an almost valid array. | No global arrangement theorem. · [Related PR #7924](https://github.com/google-deepmind/formal-conjectures/pull/7924) |
| [573](573.md) | Exact rejection probability with one relation among normals. | Fixed prefixes only. · [Related PR #10973](https://github.com/google-deepmind/formal-conjectures/pull/10973) |
| [574](574.md) | No adjacent repeated word after deleting units. Four primes per eight letters. | Cannot force a given prime. · [Related PR #8431](https://github.com/google-deepmind/formal-conjectures/pull/8431) |
| [575](575.md) | Kravatskiy via OpenAI abc. Independent step-size restriction. | External CI only. No human submission text. · [Related PR #4434](https://github.com/google-deepmind/formal-conjectures/pull/4434) |

**Scope.** The [joint citation and category proposal](zeta-status.patch) supersedes the earlier candidate for 567–570 and adds 571. The [ordinary Rudin proposal](rudin-status.patch) is independent. CI checks both patches against the current statements and a separate conditional scalar-restriction lemma. The check does not compile the full external development. The provenance and independent calculation for 575 are in [its report](575.md). The work on bases, increments and squares used separate ChatGPT agents rota104, row104 and rud104. All scripts were replayed centrally. No external service certified the auxiliary arguments.

**Submission audit.** PR searches included drafts and closed items on both upstreams. The following are third-party contributions. [#9463](https://github.com/google-deepmind/formal-conjectures/pull/9463) concerns irrationality only. [Issue #10691](https://github.com/google-deepmind/formal-conjectures/issues/10691) already tracks the OpenAI endpoints. #10973 addresses the halfway result, #7924 the Rota statements. #8420 and #8431 concern the one-or-prime property. #4434 introduced the Rudin statements. #5512 and draft #10568 address a different endpoint. Neither external proof warrants an OpenAI submission. Updating research status is substantive and no human-written description was available under the [upstream](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib](https://mathlib.org/contribute/index.html) conventions. No registration attempted.

**Retrospective.** The prior 607 evidence hashes and membership of all 138 answer rows including pre-001 were checked. Incremental PR screen since 20:20 UTC. AItoBit's [bibliographic #10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) for 406 remains open and non-draft. Third-party #10791 is about a factorial equation, unrelated to 342–343 on prime intervals. #10737 is an Agrawal statement proposal, not a proof of 307 or 308. Existing reports were not all reproved.

**Before batch 001.** Revisited [001–004](../../Research/work-green/README.md). Third-party #3386 and #2468 discuss bounds, not a proof of exponent 100 for all large inputs. The large-degree result alone leaves 002's small degrees. [#9561](https://github.com/google-deepmind/formal-conjectures/pull/9561) covers Gowers's estimate, neither the universal supremum in 003 nor the exact maximum in 004. An abstract finite optimizer does not identify a structural extremizer. Wentao Li's [#9398](https://github.com/google-deepmind/formal-conjectures/pull/9398) remains open for related Green 9 results including 006. No duplicate submission.

[Coordinate.lean](Coordinate.lean) passed [CI 50680019704](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50680019704).

```
2026-12-20T21:11:44.6202473Z 'Batch104.atThree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite104.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and e93ae72c224b7bcab07254724846a14fb5a1ee9e. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
