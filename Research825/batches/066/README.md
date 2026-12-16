# Batch 066 · Local IDs 380–384

16 December 2026 · [Prior review](../065/README.md) · [Results](../../RESULTS.md)

Both source files matched the pinned inventory. Five partial results. The [13 declarations](../../checks/Pair66.json) compiled with Lean 4.16.0 and Std. [Pair66](Pair66.md) gives the precise quantifier and residue reductions. The analytic estimates and the conversions to the upstream predicates were not compiled. Two [replays](replay.sh) agreed with the [log](../../checks/finite066.log).

| ID | Evidence | Reason for withholding a solution PR |
|---|---|---|
| [380](380.md) | [Binary matrices](simple.py) | The construction needs short coordinate transvections. |
| [381](381.md) | [Linear forms](forms.py) | A squarefree product with one chosen prime does not force the rest prime. |
| [382](382.md) | [Good differences](pairs.py) | A syndetic set of multipliers need not contain 1. |
| [383](383.md) | [Orders of units](safe.py) | The witness count has no growing lower bound. |
| [384](384.md) | [Signed divisors](cousin.py) | Only the small-divisor term has an asymptotic here. |

## Upstream review

Searches in both upstreams covered Babai and diameter, Dickson, generalized twin primes, Sophie Germain and cousin primes. For 380 the nearby third-party [#9176](https://github.com/google-deepmind/formal-conjectures/pull/9176) concerns Green 79. For 381–384 [#3655](https://github.com/google-deepmind/formal-conjectures/pull/3655) is ayushshrivastv's reference and wording change. Related proposals include [#4684](https://github.com/google-deepmind/formal-conjectures/pull/4684) on Polignac for 382, StevenHrovat's [#10422](https://github.com/google-deepmind/formal-conjectures/pull/10422) and [#10285](https://github.com/google-deepmind/formal-conjectures/pull/10285) on related statements for 383, and derekste's [#10360](https://github.com/google-deepmind/formal-conjectures/pull/10360) on sums for 384. These are third-party contributions. No matching OpenAI solution PR was identified. No new status change, bibliographic submission or registration. Searches for PR updates since 14:10 UTC left prior decisions through 065 unchanged.

Next pending local IDs are 385–389.
