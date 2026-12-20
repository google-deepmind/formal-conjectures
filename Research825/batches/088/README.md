# Batch 088 · Local IDs 491–495

20 December 2026 · [Prior review](../087/README.md) · [Results](../../RESULTS.md)

Five partial results. A strict five-eighths row threshold limits the number of distinct columns to rank plus two. For p = 3, the capped Littlewood constant at M = 28 is 3892/29525.

| ID | Evidence | Submission decision |
|---|---|---|
| [491](491.md) | Reversal construction with algebraic independence and a dimension bound. | The common denominator hypothesis fails for some pairs. · [Related PR #3381](https://github.com/google-deepmind/formal-conjectures/pull/3381) |
| [492](492.md) | Exact reduction, effective periodic approximation and twelve ranges of sharp capped values. | The limit over caps is unresolved. · [Related PR #9534](https://github.com/google-deepmind/formal-conjectures/pull/9534) |
| [493](493.md) | Conditional transfer and an obstruction to descending coefficients. | The external input has restricted scope and was not replayed. · [Related PR #5442](https://github.com/google-deepmind/formal-conjectures/pull/5442) |
| [494](494.md) | Structured protocols and a sharp density threshold. | The estimates do not cover general low-density inputs. · [Related PR #10136](https://github.com/google-deepmind/formal-conjectures/pull/10136) |
| [495](495.md) | The real-velocity target holds when twice the rational rank is at least the runner count. | Low rank includes the unresolved integer case. · [Related PR #10839](https://github.com/google-deepmind/formal-conjectures/pull/10839) |

**Additional results.** [The density argument](dense.md) and [boundary checks](dense.py) complement the four-basis method in ID 494. The [exact output](dense.log) covers 5,460 pairs of conditions. The protocol lemmas concern an explicit row code only. Neither rank estimates nor the general conjecture follow without additional work. ID 492 uses closed forbidden intervals and periodic witnesses to certify all caps from 1 through 64 for p = 2 and from 1 through 60 for p = 3. The cap 28 witness has period 20, and strict survival ends at step 23.

**Submission audit.** Searches in both upstream repositories included drafts. The links in the table are prior work by others. #3381 closed without merging and relied on placeholders. The open #9534 by synsis concerns a quadratic variant in a different collection. #5442 introduced the local uniformization target. #10136 by raidwaleed concerns log-rank lower bounds. The draft #10839 and [#10840](https://github.com/google-deepmind/formal-conjectures/pull/10840) concern restricted runner configurations. No independent correction identified for openai/math. No new solution or standalone reference change ready to submit. ID 406 remains covered by the separate AItoBit [bibliography PR](https://github.com/google-deepmind/formal-conjectures/pull/10923).

[Code.lean](Code.lean) passed [CI 50642689268](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50642689268). The audited workflow input matched the saved file.

```
2026-12-20T15:22:19.4490615Z 'Batch088.row_protocol' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T15:22:19.4491364Z 'Batch088.coded_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite088.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
