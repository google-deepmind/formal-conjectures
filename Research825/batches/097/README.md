# Batch 097 · Local IDs 536–540

20 December 2026 · [Prior review](../096/README.md) · [Results](../../RESULTS.md)

External negative answer for 537 and four partial results. A separate parameter calculation for the edge construction remains conditional.

| ID | Evidence | Submission decision |
|---|---|---|
| [536](536.md) | Uniform sieve survivors and prefixes forcing composite completions. | Sieve survivors need not be prime. · [Related PR #7207](https://github.com/google-deepmind/formal-conjectures/pull/7207) |
| [537](537.md) | Appozai disproof independently replayed via Wildberger in Lean. Gu gives a different construction. | Third-party issue 10814 tracks a formal submission. The related PR only clarifies connectedness. · [Related PR #8115](https://github.com/google-deepmind/formal-conjectures/pull/8115) |
| [538](538.md) | Fifteen Pell prime indices certified through 500. | Infinitude remains unproved. · [Related PR #4116](https://github.com/google-deepmind/formal-conjectures/pull/4116) |
| [539](539.md) | Constructive finite tree for each fixed odd support size. | No uniform bound or infinite family. |
| [540](540.md) | Truncated divisor-sum test for even perfect candidates. | No unbounded sequence passing the test. |

**Scope.** [Independent Lean replay for 537](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50662835679) succeeded with standard axioms only. See [the audit](537.md) and [output](replay537.log). Appozai's bipartite-square construction and Wildberger's Mathlib bridge differ from Gu's edge example. The local parameter reduction for the latter is conditional. The separate Weight file proves the exact change in weighted mass on a move and a monotonicity bound on a reachable distribution. That bound alone does not disprove the conjecture. The palindrome estimate relies on published distribution and sieve theorems. Perfect-number infinitude remains unresolved for each of the two targets.

**Submission audit.** Searched both upstream repositories including closed PRs and drafts by module, subject, and relevant identifiers. Third-party #7207, #8115 and [#1811](https://github.com/google-deepmind/formal-conjectures/pull/1811) address the statements or their domains. #4116 handles a Pell formula. Third-party [#3147](https://github.com/google-deepmind/formal-conjectures/pull/3147) and [#2623](https://github.com/google-deepmind/formal-conjectures/pull/2623) concerned odd perfect numbers and closed unmerged. For 537, Wildberger's [issue #10814](https://github.com/google-deepmind/formal-conjectures/issues/10814) tracks a prospective registry submission. No registry acceptance confirmed here. [Contributing rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) call for waiting on a pending registry entry. No duplicate issue or status PR. No independently human-written submission or eligible change for openai/math identified.

**Previous records.** Reconciled the per-ID hashes and RESULTS including the pre-batch records. Retained the selective [095 audit](../095/README.md) where unchanged. AItoBit's [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) on ID 406 again checked open and non-draft. It cites Desai and does not verify a solution. No claim to have redone every prior proof.

[Weight.lean](Weight.lean) passed [CI 50662746896](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50662746896).

```
2026-12-20T18:28:34.4908967Z 'Batch097.account' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T18:28:34.4909893Z 'Batch097.path_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite097.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
