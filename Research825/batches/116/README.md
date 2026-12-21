# Batch 116 · Local IDs 631–635

21 December 2026 · [Prior review](../115/README.md) · [Results](../../RESULTS.md)

External Schanuel consequences for five real powers, including a direct external Lean result for exp(e).

| ID | Evidence | Submission decision |
|---|---|---|
| [631](631.md) | Two-dimensional deduction for exp(π²). | Field-degree argument not mechanized. |
| [632](632.md) | OpenAI direct theorem for exp(e), with external comparison. | No independent local replay or confirmed registry link. |
| [633](633.md) | OpenAI Corollary 1.2 includes π^e. | Citation needs human review. No independent proof submission. |
| [634](634.md) | Three-dimensional deduction for π^√2. | Independent argument needs formal field inclusion. |
| [635](635.md) | Independent triple containing π^π. | Tower deduction awaits review. |

**Evidence.** [The joint argument](joint.md) derives an eight-coordinate independence statement using OpenAI's result. The Lean file checks the projections conditional on that statement and injectivity in the exponent. Only 632 was matched here to an exact external challenge solution. Run sh replay.sh with Python 3.11 for the independent interval tests.

**Submission review.** Searched both upstreams including drafts by file, Schanuel and declaration names. No verified correction to openai/math. A coherent citation update would need human review of the external evidence, issue linkage, a project build and human-written substantive text under the [contribution process](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib conventions](https://mathlib.org/contribute/index.html). A status citation does not require a proof link. For a new formal_proof link no matching accepted Palomar record was confirmed.

**Earlier work.** Verified 667 previous evidence hashes and the proposed-answer list including pre-batch records. Rechecked AItoBit's open non-draft citations [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) for 406 and [#10984](https://github.com/google-deepmind/formal-conjectures/pull/10984) for 584, merged citation [#10579](https://github.com/google-deepmind/formal-conjectures/pull/10579) for 209, and open bound [#10951](https://github.com/google-deepmind/formal-conjectures/pull/10951) for 707. Third-party references [#9398](https://github.com/google-deepmind/formal-conjectures/pull/9398) for 006 and [#10394](https://github.com/google-deepmind/formal-conjectures/pull/10394) for 621 remain open, as does proof proposal [#10492](https://github.com/google-deepmind/formal-conjectures/pull/10492) for 775. The [previous candidates](../115/submission-review.md) still need review. No duplicate or edit indicated.

[Joint.lean](Joint.lean) passed [CI 50704938890](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50704938890).

```
2026-12-21T01:09:22.0296930Z 'Batch116.powers' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-21T01:09:22.0300057Z 'Batch116.power_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite116.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and 280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
