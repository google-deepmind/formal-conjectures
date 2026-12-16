# Batch 051 · Local IDs 305–309

16 December 2026 · [Prior review](../046/Review.md) · [047](../047/README.md) · [048](../048/README.md) · [049](../049/README.md) · [050](../050/README.md) · [Results](../../RESULTS.md)

Five partial results. The three current source files agree with the catalog blobs.

| ID | Progress and exact experiment | Submission examination on 16 December |
|---|---|---|
| [305](305.md) | [Bernoulli gcd](bern.py) and two limiting density intervals. | [8706](https://github.com/google-deepmind/formal-conjectures/pull/8706) covers related characterizations. The tail bound does not exclude isolated exceptions. |
| [306](306.md) | [Largest-prime sieve](giuga.py) excludes 5,054 compatible parameters under the stated size and divisibility assumptions. | [8792](https://github.com/google-deepmind/formal-conjectures/pull/8792) concerns an example. The cofactor remains unbounded. |
| [307](307.md) | [Repeated factors through 100,000](aks.py) excluded by a lifting criterion and computation. | [3610](https://github.com/google-deepmind/formal-conjectures/pull/3610) introduced the question. Squarefree case missing. |
| [308](308.md) | [Split-prime criterion](pop.py) and 394,380 reduced exponent tests. | Same source. Missing nonsplit cases. |
| [309](309.md) | [Specialization and inseparable repair](albert.py) with four skew Laurent examples. | [10279](https://github.com/google-deepmind/formal-conjectures/pull/10279) concerns degree two. General characteristic-zero problem remains. |

The table links third-party PRs. AItoBit [fork commit fcdc96ab](https://github.com/AItoBit/formal-conjectures/commit/fcdc96ab74591cbfdfa83c8c15973e629e7cbcc7) corrects the Popovych source and scope for 307–308. Its readback matches the prepared text. Removing block comments leaves the Lean text unchanged. This is a documentation proposal, with no upstream PR. The upstream module requires Lean 4.34.1 with the matching Mathlib build, unavailable here. A human PR description is also required under the [contribution rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [linked AI conventions](https://mathlib.org/contribute/index.html). Neither upstream update search since 06:25 UTC identified changes to the earlier decisions.

Two [finite replays](replay.sh) agreed with [the log](../../checks/finite051.log). The local Lean 4.16.0 build and [eight axiom checks](../../checks/Congruence51.json) passed, with only standard dependencies. [The formal part](Congruence51.md) concerns folded coefficients. The bridge to the quotient ring and the other arguments remain written.

Next pending local IDs are 310–314. For 310 use the reduction in 309 as input and seek a distinct characteristic-zero argument.
