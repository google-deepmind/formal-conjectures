# Batch 102 · Local IDs 561–565

20 December 2026 · [Prior review](../101/README.md) · [Results](../../RESULTS.md)

Five partial results including a denominator-free exclusion and two reconstruction criteria.

| ID | Evidence | Submission decision |
|---|---|---|
| [561](561.md) | Excluded every nonzero scaled side offset through 10000. | The offsets can all grow. |
| [562](562.md) | Two walk sequences recover missing neighbourhoods in 9984 small extensions. | A fixed card can fail. · [Related PR #8664](https://github.com/google-deepmind/formal-conjectures/pull/8664) |
| [563](563.md) | Walk and degree invariants suffice in all 1035 eligible order-seven classes. | No guarantee for arbitrary order. · [Related PR #7992](https://github.com/google-deepmind/formal-conjectures/pull/7992) |
| [564](564.md) | Second-order lower bound on primes passing a growing initial segment. | Late irregularity uncontrolled. · [Related PR #10408](https://github.com/google-deepmind/formal-conjectures/pull/10408) |
| [565](565.md) | Factorial moment bounds for small prime factors. | Large factors uncontrolled. · [Related PR #5165](https://github.com/google-deepmind/formal-conjectures/pull/5165) |

**Scope.** The standalone Lean 4.34.1 calculation checks the finite residue tables for 561 without using an upstream theorem. The geometric reasoning, enumeration and analytic estimates are separate. ChatGPT agents quasi101, five101, tau101 and thabit101 investigated 562 through 565 respectively. The two graph checks use different enumeration methods and agree on the order-seven class count.

**Submission audit.** Both upstreams searched, including drafts and closed PRs. [#8664](https://github.com/google-deepmind/formal-conjectures/pull/8664) and #7992 cover special cases. #10408 concerns irregular primes. The unmerged #3080 is not a solution to 564. #5165 states the question and [#10534](https://github.com/google-deepmind/formal-conjectures/pull/10534) discusses other bases. These are third-party contributions. No complete answer or verified bibliographic change ready for either upstream, and no new human-written submission text. The square question is distinct from the open bibliographic PR for ID 406.

[Residues.lean](Residues.lean) passed [CI 50673723332](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50673723332).

```
2026-12-20T20:07:37.1207885Z 'Batch102.parity' does not depend on any axioms
2026-12-20T20:07:37.1235102Z 'Batch102.third' does not depend on any axioms
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite102.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
