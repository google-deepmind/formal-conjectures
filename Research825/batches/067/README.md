# Batch 067 · Local IDs 385–389

16 December 2026 · [Prior review](../066/README.md) · [Results](../../RESULTS.md)

All four current upstream sources matched their inventory versions. Five partial results. The [seven axiom checks](../../checks/Lift67.json) concern the algebra of the larger extension only. Lean 4.16.0 and Std compiled the local project. Both [replays](replay.sh) agreed with the [log](../../checks/finite067.log).

| ID | Evidence | Submission decision |
|---|---|---|
| [385](385.md) | [Isolation test](six.py) | A semiprime at the second endpoint remains possible. [#3655](https://github.com/google-deepmind/formal-conjectures/pull/3655) updated Dickson references. |
| [386](386.md) | [Pell search](extend.py) and [Lean](Lift67.md) | The cutoff and regular construction do not prove global uniqueness. [#4406](https://github.com/google-deepmind/formal-conjectures/pull/4406), [#6013](https://github.com/google-deepmind/formal-conjectures/pull/6013) and [#7896](https://github.com/google-deepmind/formal-conjectures/pull/7896) include statements and auxiliary cases. |
| [387](387.md) | [Rational clique search](seven.py) | The branch containing both signs of one is restricted. No full septuple was certified. Same source as 386. |
| [388](388.md) | [Covariance](divisor.py) | No pointwise bound at the conjectured exponent. [#8354](https://github.com/google-deepmind/formal-conjectures/pull/8354) links other results and [#9077](https://github.com/google-deepmind/formal-conjectures/pull/9077) concerns the optimization constant. |
| [389](389.md) | [Unique transcripts](threshold.py) | Verification does not give deterministic search. [#4416](https://github.com/google-deepmind/formal-conjectures/pull/4416) and [#5423](https://github.com/google-deepmind/formal-conjectures/pull/5423) concern the formulation and related questions. |

## Publication review

The links above are third-party PRs. Searches on both upstreams covered sexy primes, Dickson, Diophantine tuples, Dirichlet divisor, 2612.02554 and discrete logarithm. No matching OpenAI solution PR was identified. The [AItoBit bibliography branch for 388](https://github.com/AItoBit/formal-conjectures/commit/78a77cfe3b9403b65089171c4afd8fdf25f159e6) records Hu's [Theorem II.1.2](https://arxiv.org/pdf/2612.02554v2#page=30). Readback confirmed a module-comment change only. It reports a preprint claim. The upstream toolchain build and the human-written PR description under [project](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib](https://leanprover-community.github.io/contribute/index.html) conventions are outstanding. No new upstream submission.

**Earlier result rechecked, ID 671.** The PR delta since 14:15 UTC showed rickbarkley's [#10675](https://github.com/google-deepmind/formal-conjectures/pull/10675) for Written on the Wall II, problem 137. Its [pinned wrapper](https://github.com/amos-labs/wowii-137-proof/blob/7cf4768901e8d413638beaf80999a5d00e273ad3/Solution.lean#L16-L20) matches the displayed binders and inequality. It and lukeivers's [#10389](https://github.com/google-deepmind/formal-conjectures/pull/10389) were both open. These third-party proposals link formal solutions. No duplicate submission, external dependency build or change of the [local written status](../../catalog/WrittenOnTheWallII/671.md). All other earlier decisions stand.

Next pending local IDs are 390–394.
