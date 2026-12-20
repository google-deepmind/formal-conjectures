# Batch 083 · Local IDs 465–469

20 December 2026 · [Prior review](../082/README.md) · [Results](../../RESULTS.md)

Five affirmative consequences of external work by OpenAI. A joint argument gives algebraic independence assuming the released Schanuel bound.

| ID | Evidence | Submission decision |
|---|---|---|
| [465](465.md) | The product eπ is transcendental by independence of e and π. | External input not rebuilt. Human status review outstanding. |
| [466](466.md) | The released power theorem gives transcendence of e raised to e. | External input not rebuilt. Human status review outstanding. |
| [467](467.md) | The five-constant corollary includes π raised to e. | External input not rebuilt. Human status review outstanding. |
| [468](468.md) | A rank-three application gives transcendence of π raised to π. | External input not rebuilt. Human status review outstanding. |
| [469](469.md) | The natural logarithm of π cannot be rational under independence of e and π. | External input not rebuilt. Human status review outstanding. |

[Joint proof](joint.md) and [Product.lean](Product.lean). The compiled code proves a conditional implication only. Its input is algebraic independence. Lema's dependency check identified this same obligation. Literature cross-checks via Undermind included Trojovská and Trojovský on power towers and Marques and Sondow on algebraic powers. The claims here use the December 2026 OpenAI release, credited in each report. None of the five finite exclusions implies irrationality.

PR review across states in both repositories used all five names, Wikipedia/Irrational and Schanuel. Third-party [#3380](https://github.com/google-deepmind/formal-conjectures/pull/3380) was closed unmerged and relied on placeholders. The draft [#4951](https://github.com/google-deepmind/formal-conjectures/pull/4951) is tooling. [Issue #10691](https://github.com/google-deepmind/formal-conjectures/issues/10691) concerns the input for 465. No matching verified correction for openai/math. A substantive status change needs human assessment, a check of pending registry entries and human-authored issue and PR descriptions under [upstream](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib](https://mathlib.org/contribute/index.html) conventions.

[Product.lean](Product.lean) passed [CI 50634516217](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50634516217). The audited workflow input matched the saved file.

```
2026-12-20T14:05:29.4934082Z 'Batch083.irrational_product' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T14:05:29.4940399Z 'Batch083.irrational_e_times_pi_of_independence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite083.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and ecc6eb8fff91580c0a16ad135adae1d1323b2c35. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
