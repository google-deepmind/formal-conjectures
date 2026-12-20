# Batch 095 · Local IDs 526–530

20 December 2026 · [Prior review](../094/README.md) · [Results](../../RESULTS.md)

Four partial advances and one external affirmative answer reported in preprints for 530.

| ID | Evidence | Submission decision |
|---|---|---|
| [526](526.md) | Strict separation for a paired Laurent family in every dimension. | Unrelated polynomials remain possible. · [Related PR #9454](https://github.com/google-deepmind/formal-conjectures/pull/9454) |
| [527](527.md) | Exact order needed to reach the constant term at graded vertices. | A special class of domains. · [Related PR #8204](https://github.com/google-deepmind/formal-conjectures/pull/8204) |
| [528](528.md) | Uniform depth criterion and all reduced loop tables through order six. | No uniform bound in general. · [Related PR #8204](https://github.com/google-deepmind/formal-conjectures/pull/8204) |
| [529](529.md) | A universal integral relation test for class four. | Universal membership remains undecided. · [Related PR #8204](https://github.com/google-deepmind/formal-conjectures/pull/8204) |
| [530](530.md) | Kızmaz and Xu report affirmative answers in preprints, without full independent replay here. | Preprint verification and human review outstanding. · [Related PR #10669](https://github.com/google-deepmind/formal-conjectures/pull/10669) |

**Scope.** The 529 reduction leaves at most 32 target rows but an infinite set of relations. Its Hermite computations use SymPy. The two 530 preprints give the requested statement, with the odd and even cases separately identified in Kızmaz. The status records an external proposed answer only. The independent subgroup calculations and the sufficient criterion about moving a central point do not verify the general theorem. In particular automorphisms in the split examples need not move any central point. No independent full proof check or priority judgment. Third-party [#10681](https://github.com/google-deepmind/formal-conjectures/pull/10681) and #10669 link known results, not the new general proof.

**Submission audit.** Both upstream searches included drafts. No complete new contribution to openai/math identified. No independent human-written PR text was supplied for a substantive bibliography or status change under [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib](https://mathlib.org/contribute/index.html) conventions. Third-party #9454 is about Lawton, and #8204 introduced the group and ring statements.

**Earlier work.** Checked the previous 562 evidence hashes against the index and reconciled the 129 proposed answers in RESULTS, including pre-001 records. Reviewed PR changes since 17:00 UTC on 20 December, not a fresh proof audit of every entry. For 179, [#10976](https://github.com/google-deepmind/formal-conjectures/pull/10976) covers variants. For 240, 309, 310 and 472, [#10785](https://github.com/google-deepmind/formal-conjectures/pull/10785) likewise covers narrower results. The [existing third-party PR for 240](https://github.com/google-deepmind/formal-conjectures/pull/8097) remains open. AItoBit's bibliographic [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) for 406 remains open and non-draft. The [prior 512 decision](../092/512.md) stands, with third-party #10591 closed unmerged. No duplicate action.

[Moved.lean](Moved.lean) passed [CI 50660618019](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50660618019).

```
2026-12-20T18:09:13.9510168Z 'NonInnerAutomorphism.nonInner_orderOf_eq_prime_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T18:09:13.9511385Z 'Batch095.moved_center' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite095.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
