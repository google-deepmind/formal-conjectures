# Batch 065 · Local IDs 375–379

16 December 2026 · [Prior review](../064/README.md) · [Results](../../RESULTS.md)

All five upstream source files matched the pinned inventory. One affirmative transfer from an external theorem and four partial results. The local project compiled with Lean 4.16.0 and Std. The [12 axiom checks](../../checks/Odd65.json) cover only the arithmetic model of 377. Both [replays](replay.sh) agreed exactly with the [log](../../checks/finite065.log).

| ID | Evidence | Submission decision |
|---|---|---|
| [375](375.md) | [Stabilizer counts](ten.py) | A residue class leaves the value unspecified. Third-party [#3424](https://github.com/google-deepmind/formal-conjectures/pull/3424) introduced the problem. [#8264](https://github.com/google-deepmind/formal-conjectures/pull/8264) concerns the separate formula. |
| [376](376.md) | [Disk checks](zeta.py) | DomTheDeveloper already proposed the exact status change in [#8456](https://github.com/google-deepmind/formal-conjectures/pull/8456), still open at review. [#8458](https://github.com/google-deepmind/formal-conjectures/pull/8458) was closed unmerged. [#9389](https://github.com/google-deepmind/formal-conjectures/pull/9389) concerns other estimates. |
| [377](377.md) | [Factor exclusion](spoof.py) and [Lean](Odd65.md) | [#8058](https://github.com/google-deepmind/formal-conjectures/pull/8058) introduced the question. Arbitrary residual factors remain untreated. |
| [378](378.md) | [Parity correction](blocks.py) | The structured coupling leaves general unitaries open. frido22's [#8564](https://github.com/google-deepmind/formal-conjectures/pull/8564) for order two closed unmerged. |
| [379](379.md) | [Exact diameters](diam.py) | The upper bound for a family of generating sets is insufficient. No matching solution PR identified. |

The cited PRs are third-party contributions. The 376 argument uses a separate elementary critical-line estimate and external RH. Neither the upstream project nor the external proof was compiled locally. Searches across both upstreams covered the declaration or file names, Descartes numbers, spoof perfect numbers, the determinantal conjecture, de Oliveira, Babai–Seress and alternating diameters. No matching OpenAI PR or independently checked bibliographic correction was identified. The update search since 14:06 UTC left decisions through 064 unchanged. No new PR or registration.

Next pending local IDs are 380–384.
