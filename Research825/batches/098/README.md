# Batch 098 · Local IDs 541–545

20 December 2026 · [Prior review](../097/README.md) · [Results](../../RESULTS.md)

Five partial results including a local covering theorem and a sharp witness bound on a restricted domain.

| ID | Evidence | Submission decision |
|---|---|---|
| [541](541.md) | Period restriction for the divisor-sum graph. | Does not force a nontrivial period. · [Related PR #8058](https://github.com/google-deepmind/formal-conjectures/pull/8058) |
| [542](542.md) | Obstructions to finite sieves even for coprime exponents. | No infinitude proof. Historical wording unverified. · [Related PR #4766](https://github.com/google-deepmind/formal-conjectures/pull/4766) |
| [543](543.md) | A paired representation test through two million. | No global coverage. · [Related PR #1790](https://github.com/google-deepmind/formal-conjectures/pull/1790) |
| [544](544.md) | Two terms suffice locally at every modulus with a prime-power counting bound. | No bound on all exceptional integers. · [Related PR #8645](https://github.com/google-deepmind/formal-conjectures/pull/8645) |
| [545](545.md) | Sharp witness bound with one-sided bit drift. | Mixed drift still unresolved. · [Related PR #8204](https://github.com/google-deepmind/formal-conjectures/pull/8204) |

**Scope.** The 543 Lean file concerns the construction from two symmetric pairs. The parity converse and modular argument are on paper. The four-term maximum in 544 differs from the comment's count claim. The 545 test distinguishes finite matches from infinite words.

**Submission audit.** Both upstream searches included drafts and closed PRs. Third-party #8058, #4766, #1790 and #8204 concern source statements, while third-party #8645 addresses the finite count equivalence. For 542 we checked the byline and found no matching correction in the Pierpont and Gleason PR searches. The precise historical attribution still needs review of the original passage. No complete result for either upstream, and no human-written substantive submission supplied under [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib](https://mathlib.org/contribute/index.html) conventions.

**Earlier work.** Compared the previous 577 evidence hashes, 131 RESULTS entries including pre-001 and changes to upstream PRs since 18:28 UTC on 20 December. No fresh full proof audit of unchanged entries. AItoBit's [bibliographic #10923 for 406](https://github.com/google-deepmind/formal-conjectures/pull/10923) is open and non-draft. The [097 review](../097/README.md) records the third-party formal result at 537. No competing submission.

**Pre-001 follow-up.** The third-party disproof [#9022](https://github.com/google-deepmind/formal-conjectures/pull/9022) for 707 and the AItoBit counting bound [#10951](https://github.com/google-deepmind/formal-conjectures/pull/10951) are both open and distinct. The independent bound does not certify the disproof. For 775 [#10492](https://github.com/google-deepmind/formal-conjectures/pull/10492) is open and the prior model correspondence gap remains. AItoBit's [#10579](https://github.com/google-deepmind/formal-conjectures/pull/10579) on 209 was merged and cites existing examples. No duplicate PR or fresh proof claim.

[Pair.lean](Pair.lean) passed [CI 50667916434](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50667916434).

```
2026-12-20T19:15:27.9117552Z 'Batch098.six' depends on axioms: [propext]
2026-12-20T19:15:27.9117957Z 'Batch098.pair' depends on axioms: [propext]
2026-12-20T19:15:27.9118445Z 'Batch098.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite098.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
