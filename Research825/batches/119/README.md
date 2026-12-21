# Batch 119 · Local IDs 646–650

21 December 2026 · [Prior review](../118/README.md) · [Results](../../RESULTS.md)

Five partial results including a three-prime obstruction and the distinction between the cardinal and perfect-set formulations of Vaught.

| ID | Evidence | Submission decision |
|---|---|---|
| [646](646.md) | Dyadic parity deficit with a square correction. | Chen and bounded gaps do not imply fixed gap two. · [Related PR #10464](https://github.com/google-deepmind/formal-conjectures/pull/10464) |
| [647](647.md) | Six negative trace types and a sharp local obstruction. | No bound on all outside coordinates. · [Related PR #8643](https://github.com/google-deepmind/formal-conjectures/pull/8643) |
| [648](648.md) | Reduction to Frankl as a consequence and a dyadic pair criterion. | The extra intersection hypothesis remains. · [Related PR #5839](https://github.com/google-deepmind/formal-conjectures/pull/5839) |
| [649](649.md) | Infinite obstruction at three prime factors and coverage through 1,000,001. | No unrestricted coverage proof. · [Related PR #9960](https://github.com/google-deepmind/formal-conjectures/pull/9960) |
| [650](650.md) | CH equivalence given a reported external first-order spectrum. | Unreplayed spectrum and universe transfer. The prior placeholder proposal was closed. · [Related PR #3384](https://github.com/google-deepmind/formal-conjectures/pull/3384) |

**Scope.** Run sh replay.sh with assertions enabled in Python 3.11. The Lean file isolates the logical split under Chen's hypothesis and the parity consequence of tightness. Neither is the catalog target. The remaining arguments are informal. ChatGPT agents union119, untouch119 and vaught119 contributed the corresponding reports and scripts. The first-order spectrum construction and other external dependencies have not been independently compiled.

**Prior submissions.** Checked the previous reports, the proposed answers including pre-batch records and 682 evidence hashes. Rechecked AItoBit's open bibliographic [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) for 406 and [#10984](https://github.com/google-deepmind/formal-conjectures/pull/10984) for 584, merged citation [#10579](https://github.com/google-deepmind/formal-conjectures/pull/10579) for 209 and open bound [#10951](https://github.com/google-deepmind/formal-conjectures/pull/10951) for 707. Third-party [#9398](https://github.com/google-deepmind/formal-conjectures/pull/9398) for 006, [#10394](https://github.com/google-deepmind/formal-conjectures/pull/10394) for 621 and proof proposal [#10492](https://github.com/google-deepmind/formal-conjectures/pull/10492) for 775 are open. No draft among those seven. No duplicate or edit warranted.

**Current review.** Searched both upstreams including drafts by file and topic. No verified change to OpenAI's work identified. [Contribution rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) require issue linkage and a build and adopt [Mathlib AI conventions](https://mathlib.org/contribute/index.html). A status citation is distinct from a registered proof link. The [earlier candidates](../115/submission-review.md), [recent external deductions](../116/README.md) and 650 need human evaluation and human-written substantive submissions. No Palomar registration.

[Initial build](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50711646576) rejected a missing module description. Added the description without changing the proofs.

The final section of [649](649.md) gives a separate density estimate for restricted preimages. The untouch119 agent also reviewed the argument for fixed K and α below one. This argument has no Lean verification.

[Boundary.lean](Boundary.lean) passed [CI 50712405752](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50712405752).

```
2026-12-21T02:16:38.8721475Z 'Batch119.chen_split' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-21T02:16:38.8722341Z 'Batch119.tight_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite119.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and 280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
