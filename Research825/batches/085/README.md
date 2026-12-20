# Batch 085 · Local IDs 476–480

20 December 2026 · [Prior review](../084/README.md) · [Results](../../RESULTS.md)

Five partial results. A paper counting argument implies that the reciprocal series of Keith numbers converges in every fixed base. Infinitude in base ten remains unresolved.

| ID | Evidence | Submission decision |
|---|---|---|
| [476](476.md) | A counting bound implies reciprocal convergence in every fixed base. | Infinitude remains open. Linked proof concerns an earlier upper bound. · [Related PR #9597](https://github.com/google-deepmind/formal-conjectures/pull/9597) |
| [477](477.md) | Tested 10,626 circular-unit components at prime conductors through 499. | No uniform nondivisibility argument. Existing statement PR. · [Related PR #297](https://github.com/google-deepmind/formal-conjectures/pull/297) |
| [478](478.md) | All exponents at normalized maximum base at most 27. | Unbounded height remains. The positivity fix is already merged. · [Related PR #4835](https://github.com/google-deepmind/formal-conjectures/pull/4835) |
| [479](479.md) | An infinite family excluded and 23,746,353 gap tests at bounded reduced pair height. | Other pairs remain. The Lean implication assumes 478. · [Related PR #3678](https://github.com/google-deepmind/formal-conjectures/pull/3678) |
| [480](480.md) | A sieve estimate for rough composites and exact checks through n = 6,000. | The survivor lower bound is missing. Prior status correction merged. · [Related PR #9002](https://github.com/google-deepmind/formal-conjectures/pull/9002) |

**Scope.** The current queue passed directly from 474 to 476. The prior [negative result for 475](../../Research/work-kaplansky/README.md) already supplies a witness conditional on an external existence theorem. On rechecking, [#8213](https://github.com/google-deepmind/formal-conjectures/pull/8213) and [#9437](https://github.com/google-deepmind/formal-conjectures/pull/9437) propose overlapping changes and [#9415](https://github.com/google-deepmind/formal-conjectures/pull/9415) links a formal proof. All three are open, third-party and non-draft. No duplicate.

**Literature and PR audit.** Undermind identified Klazar and Luca's counting paper and Federico Ignacio Zamponi's 2026 mirror subclass. The latter abstract imposes a separate incidence constraint. We make no priority claim for the [general counting argument](476.md). Its [modular decoder](decode.py) matched exhaustive enumeration for every full length through 100,000 in bases 2 through 10, including the corrected binary prefix rule. No Lean check of the asymptotic estimate.

Searched both upstream repositories across PR states for names, variants and declaration identifiers. The open third-party [#9597](https://github.com/google-deepmind/formal-conjectures/pull/9597) and merged [#9677](https://github.com/google-deepmind/formal-conjectures/pull/9677) cover a previous counting bound. The closed draft [#3677](https://github.com/google-deepmind/formal-conjectures/pull/3677) preceded merged [#3678](https://github.com/google-deepmind/formal-conjectures/pull/3678) and the later positivity correction. [#9002](https://github.com/google-deepmind/formal-conjectures/pull/9002) and [#9193](https://github.com/google-deepmind/formal-conjectures/pull/9193) correct the Legendre record. No complete new solution or verified correction to either upstream repository. No SAT step.

**Lean audit.** The hypothesis of five_three_of_general restates 478 verbatim in mathematical content, including positive list lengths and disjointness only across the two sides. Cancellation supplies disjointness in the special case. As also flagged by Lema, the general inequality remains a premise. The proof never invokes the upstream placeholder.

[Digits.lean](Digits.lean) passed [CI 50636874864](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50636874864). The corrected job input matched the saved file. An earlier job pointed at the wrong directory and is excluded.

```
2026-12-20T14:26:11.6789277Z 'Keith085.bound' depends on axioms: [propext, Quot.sound]
2026-12-20T14:26:11.6811664Z 'Keith085.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T14:26:11.6812101Z 'Keith085.unique_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Fifths.lean](Fifths.lean) passed [CI 50636547343](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50636547343). The audited workflow input matched the saved file.

```
2026-12-20T14:23:24.1111628Z 'Batch085.five_three_of_general' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite085.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and ecc6eb8fff91580c0a16ad135adae1d1323b2c35. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
