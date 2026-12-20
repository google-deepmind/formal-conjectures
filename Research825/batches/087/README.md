# Batch 087 · Local IDs 486–490

20 December 2026 · [Prior review](../086/README.md) · [Results](../../RESULTS.md)

Four partial results and an external negative answer. OpenAI's cancellation theorem yields a nonlinearizable action for every dimension at least five.

| ID | Evidence | Submission decision |
|---|---|---|
| [486](486.md) | A two-sided lower bound on both prime coordinates for infinitely many represented integers. | Prescribed inputs are not settled. · [Related PR #177](https://github.com/google-deepmind/formal-conjectures/pull/177) |
| [487](487.md) | Uniform bounded-almost-prime variant and exact prime checks through 19,999. | Almost primes cannot replace primes. · [Related PR #177](https://github.com/google-deepmind/formal-conjectures/pull/177) |
| [488](488.md) | Flow criterion for adding a vertex and an obstruction to one-edge repair. | Recoloring is unresolved. · [Related PR #5258](https://github.com/google-deepmind/formal-conjectures/pull/5258) |
| [489](489.md) | Cartesian product lift with paired matching cuts. | The structural hypotheses exclude general regular graphs. · [Related PR #8845](https://github.com/google-deepmind/formal-conjectures/pull/8845) |
| [490](490.md) | OpenAI's affine cylinder gives counterexamples in all dimensions at least five. | Status proposal on fork. No human-written submission or Lean replay. · [Related PR #10451](https://github.com/google-deepmind/formal-conjectures/pull/10451) |

**490.** [Fork proposal](https://github.com/AItoBit/formal-conjectures/commit/3ec1a7353d990184d5dde765a0534bd0bb187475) gives the fixed-locus deduction and changes the status of the universal statement. It retains a proof placeholder in the style of the upstream statement repository. It is not a verified solution in Lean. The local argument in [490](490.md) instead uses the degree-zero algebra. The [OpenAI theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Algebra/AffineCancellation/Main.lean) is the external input. The separate comparator challenge is not a proof. No PR sent. Pending registry entries have not been ruled out and substantive human-written PR text is unavailable under the [project](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib](https://mathlib.org/contribute/index.html) conventions.

**Audit.** Searched both upstream repositories including drafts for Lemoine, linear arboricity, the linearization conjecture and Zariski cancellation. [#7729](https://github.com/google-deepmind/formal-conjectures/pull/7729) by Sanexxxx777 concerns the cancellation input, not this fixed-locus deduction. [#10451](https://github.com/google-deepmind/formal-conjectures/pull/10451) introduced the target. [#8845](https://github.com/google-deepmind/formal-conjectures/pull/8845) concerns a special case. No independent correction identified for openai/math. The exact replay requires SymPy for 490. An exploratory replay straddled a change to the recoloring experiment. Both final runs include the two extra rows. [Additional cut tests](cuts.py) matched twice on 3,350 cases.

**Follow-up for 086.** [Gap.lean](../086/Gap.lean) passed the corrected [CI 50641752582](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50641752582) with the same code as the published file. Both lower_iff and failure_iff depend only on propext, Classical.choice and Quot.sound. They assume an eligible witness. No formal proof of the general gap is inferred.

[Linearization statement CI](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50642008319) checks only the status proposal. The module build passed.

[Shift.lean](Shift.lean) passed [CI 50641882046](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50641882046). The audited workflow input matched the saved file.

```
2026-12-20T15:13:27.3323413Z 'Batch087.shift' depends on axioms: [propext, Quot.sound]
2026-12-20T15:13:27.3324386Z 'Batch087.ordinary_of_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite087.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
