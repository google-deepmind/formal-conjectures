# Batch 092 · Local IDs 511–515

20 December 2026 · [Prior review](../091/README.md) · [Results](../../RESULTS.md)

External negative answer for 512 verified in Lean, with four partial results.

| ID | Evidence | Submission decision |
|---|---|---|
| [511](511.md) | Two directional sums characterize convergence at records. | The growth conditions remain unproved. · [Related PR #8250](https://github.com/google-deepmind/formal-conjectures/pull/8250) |
| [512](512.md) | GPT-6 Astra's constant-one disproof independently replayed and transferred in Lean. | Status patch on fork only. Human description and registry review outstanding. · [Related PR #10591](https://github.com/google-deepmind/formal-conjectures/pull/10591) |
| [513](513.md) | Elementary certificates for all odd exponents through 2047. | Finite range. · [Related PR #5509](https://github.com/google-deepmind/formal-conjectures/pull/5509) |
| [514](514.md) | The Sophie Germain case and a second sufficient test. | Other exponents remain. · [Related PR #1332](https://github.com/google-deepmind/formal-conjectures/pull/1332) |
| [515](515.md) | An absolute gap between zero and positive counts of nonunit orbits. | No infinite sequence beating the threshold. · [Related PR #7866](https://github.com/google-deepmind/formal-conjectures/pull/7866) |

**512.** [Replay and transfer](512.md) of the external disproof. The [fork patch](https://github.com/AItoBit/formal-conjectures/commit/57b872a68558dffa890bac65518493bfd24b9295) is a citation and status change only. It does not install a proof. Third-party [#10591](https://github.com/google-deepmind/formal-conjectures/pull/10591) was closed unmerged. [#10843](https://github.com/google-deepmind/formal-conjectures/pull/10843) links the different constant-four upper bound, and [#9468](https://github.com/google-deepmind/formal-conjectures/pull/9468) removed the unused binder. No self-contained human-written submission available. No registry action taken.

**Prior review.** Rechecked 547 earlier evidence hashes and the 128 results including 24 pre-batch cases, using the [previous follow-up](../089/README.md) and PR changes since 16:27 UTC. This was an integrity and submission review, not a reproof. AItoBit's [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) is open and bibliographic, not a draft. Searches across both upstreams included drafts. Third-party #8250 proves infinitely many records. #5509 concerns the odd-prime reduction. [#10532](https://github.com/google-deepmind/formal-conjectures/pull/10532) concerns composite Mersenne numbers. No independent correction for openai/math found. Undermind returned a usage limit, so literature was checked separately. Replay uses SymPy.

[Status patch build](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50651127147) passed. The separate [4.34.1 portability test](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50651231364) of the external proof failed. See the [successful pinned 4.28.0 proof](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50650889522) for 512. Goel's public registry entry gives a different comparison statement. For 515 the Lean file checks the jump formula and equivalence only. The first run rejected deprecated names, which were replaced.

[Count.lean](Count.lean) passed [CI 50651279004](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50651279004).

```
2026-12-20T16:41:44.4794126Z 'Batch092.jump' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T16:41:44.4795092Z 'Batch092.infinite_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite092.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
