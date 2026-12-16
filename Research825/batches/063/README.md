# Batch 063 · Local IDs 365–369

16 December 2026 · [Prior review](../062/README.md) · [Results](../../RESULTS.md)

All five remain partial. The four upstream source files matched the pinned inventory. See each note for quantifiers, external evidence, failed extensions, the next obligation and the PR search.

| ID | Reproduction | Reason to withhold a solution PR |
|---|---|---|
| [365](365.md) | [Walsh sampler](bpp.py) | The procedure requires a bound on Fourier mass. |
| [366](366.md) | [Odd twists](odd.py) | An infinite family of triangles leaves other balanced twists untreated. |
| [367](367.md) | [Even twists](even.py) | The class-number filter is necessary in its branch and admits false positives. |
| [368](368.md) | [Linear extensions](poset.py) | Conditional balance can fail. The external full-proof claim was not replicated. |
| [369](369.md) | [Fiber permutations](conway.py) and [walk identities](Local63.md) | Necessary restrictions leave candidate parameters. |

[Replay](replay.sh) was run twice with identical [results](../../checks/finite063.log). Lean 4.16.0 compiled [13 declarations](../../checks/Local63.json) for the matrix model using Std. Its bridge to the upstream graph library remains written. No other Lean coverage is claimed. Neither upstream received a PR. Searches for PR changes since 13:49 UTC left prior decisions through 062 unchanged. The new Frame–Stewart variants concern future local ID 756. No verified change of status or separately checked bibliographic correction was established here.

Next pending local IDs are 370–374.
