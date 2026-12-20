# Batch 099 · Local IDs 546–550

20 December 2026 · [Prior review](../098/README.md) · [Results](../../RESULTS.md)

External negative answer for 546 and four partial results on prime patterns.

| ID | Evidence | Submission decision |
|---|---|---|
| [546](546.md) | Halava and Salo disprove decidability for exactly four pairs. | Human status review needed. Original statement PR only. · [Related PR #8204](https://github.com/google-deepmind/formal-conjectures/pull/8204) |
| [547](547.md) | Pell lifts preserving Liouville sign and small valuations. | No unbounded prime witnesses. · [Related PR #10471](https://github.com/google-deepmind/formal-conjectures/pull/10471) |
| [548](548.md) | Isolated almost-prime patterns in both orientations. | Seven factors still allowed. · [Related PR #4480](https://github.com/google-deepmind/formal-conjectures/pull/4480) |
| [549](549.md) | No proper powers on either side from the second index. | No control of the idempotent minima infinitely often. · [Related PR #8057](https://github.com/google-deepmind/formal-conjectures/pull/8057) |
| [550](550.md) | Quadratic norm certificates through index 150. | No infinitude theorem. · [Related PR #8057](https://github.com/google-deepmind/formal-conjectures/pull/8057) |

**Scope.** The four-pair result is due to Halava and Salo. The three-pair problem in 545 is unaffected. The transfer lemma only changes the witness representation. The other four reports distinguish individual prime tests from infinite sets of prime values. For 549 and 550 the product is over the first n primes, including the empty product at zero.

**Submission audit.** Both upstream searches included drafts, exact declaration and module names, the paper identifier and author names. Third-party #8204 introduced the four-pair target. No competing four-pair resolution located. This is a candidate for a human-reviewed negative status change with attribution. There is no confirmed accepted Palomar link here for a formal proof submission. An informal status change does not itself require that link, but the substantive PR description requires human authorship under [upstream](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib](https://mathlib.org/contribute/index.html) conventions. Third-party #10471 covers the almost-prime result only. #4480 and #8057 concern the questions. No qualifying openai/math submission identified. Earlier per-ID decisions and the [098 follow-up](../098/README.md) retained where evidence has not changed.

**End-to-end check for 546.** [Combined.lean](Combined.lean) runs in the external Lean 4.35.0 project with the two relevant upstream definitions copied into the test. [Run 50669196443](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50669196443) rebuilt the authors' theorem and applied the transfer without hypotheses. `#print axioms Batch099.four_negative` returned `[propext, Classical.choice, Quot.sound]`. See the [replay workflow](https://github.com/AItoBit/Formal-Conjectures-825/blob/6e266e32b6b7f360c40fee1d9a6641e4cbe07400/.github/workflows/099-combined.yml). The actual upstream module was tested separately with the conditional bridge below. The [status patch](546-status.patch) also passed the [upstream module build](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50668872454). This last build only checks the statement edit.

[Transfer.lean](Transfer.lean) passed [CI 50668579740](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50668579740).

```
2026-12-20T19:22:55.3512405Z 'Batch099.liftList' depends on axioms: [propext]
2026-12-20T19:22:55.3513125Z 'Batch099.same' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T19:22:55.3514242Z 'Batch099.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite099.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. For 546 the external PCP dependencies were rebuilt as described above. The checks used cached Mathlib dependencies.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
