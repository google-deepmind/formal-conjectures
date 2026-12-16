# Batch 070 · Local IDs 400–404

16 December 2026 · [Prior review](../069/README.md) · [Results](../../RESULTS.md)

All three current upstream files matched the pinned sources. Three exact rank deductions rely on external upper bounds. The two infinitude or finiteness questions remain partial. The [six calculations](replay.sh) agreed across two runs with unchanged inputs and [recorded output](../../checks/finite070.log). The local Lean 4.16 build passed, including [seven axiom checks](../../checks/Reverse70.json) for the [digit lemmas](Reverse70.md). None verifies a full catalog claim locally.

| ID | Evidence | Submission decision |
|---|---|---|
| [400](400.md) | [30 independent points at five moduli](thirty.py) | [#5072](https://github.com/google-deepmind/formal-conjectures/pull/5072) introduced the example. No replay of the Rankbound upper certificate. |
| [401](401.md) | [29 independent points and six local bits](twentynine.py) | Arithmetic upper bound from external sources. No verified local equality. |
| [402](402.md) | [28 independent points](twentyeight.py) and [second factor-base count](census.py) | An intermediate count differs from KSW by 176. The class group computation has not been replayed. |
| [403](403.md) | [Two multiple-point families](eds.py) | [#8057](https://github.com/google-deepmind/formal-conjectures/pull/8057) concerns the statements. The primitive point case remains open here. |
| [404](404.md) | [Joint residues and sieve](emirp.py) | [#5168](https://github.com/google-deepmind/formal-conjectures/pull/5168) introduced the question. Local obstructions do not settle infinitude. |

All cited PRs are third-party contributions. [#5309](https://github.com/google-deepmind/formal-conjectures/pull/5309) concerns lower bounds, separate from exact ranks. The literature would support a discussion of arithmetic versus analytic assumptions, but no independently checked formal solution or fully tested upstream change is ready. The analytic input already belongs to openai/math. No new PR. Searches across both upstreams covered Elkies, the elliptic curve rank file, Rankbound, elliptic divisibility and emirps, with a change search since 14:30 UTC.

The [review register](decisions.csv) carries prior decisions by evidence digest. A carried row is not a new mathematical review. For ID 145 the concurrent [Kourovka note](https://github.com/AItoBit/Formal-Conjectures-825/commit/795b1102926cbbc03f135746be2cf53dfeefa5eb) is preserved. I confirmed SohaibAli9's open [#10598](https://github.com/google-deepmind/formal-conjectures/pull/10598) on the same negation, so there is no duplicate submission. The original review status stays unchanged pending independent validation. For ID 671 see the [previous decision](../067/README.md).

Next pending local IDs are 405–409.
