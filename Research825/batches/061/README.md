# Batch 061 · Local IDs 355–359

16 December 2026 · [Prior review](../060/README.md) · [Results](../../RESULTS.md)

All four current source files matched the pinned inventory. Five partial contributions.

| ID | Evidence and replay | Latest submission decision |
|---|---|---|
| [355](355.md) | [Stationary examples](chowla.py) | The binary theorem does not prove all orders. |
| [356](356.md) | [Moving norm cutoff](classone.py) | No infinitude proof. Two earlier PRs acknowledge placeholders. |
| [357](357.md) | [Imaginary fields](imag.py) | The cubic-field collision limit is missing. |
| [358](358.md) | [Real fields](real.py) | Moment control leaves distinct possible limiting laws. |
| [359](359.md) | [Backward density](collatz.py) and [forward progressions](Orbit61.md) | Neither test covers all positive starts. |

Lean 4.16.0 built the local project. All [15 named checks](../../checks/Orbit61.json) passed. Two [replays](replay.sh) agreed with the [log](../../checks/finite061.log). The upstream Mathlib bridge was not built.

The [AItoBit documentation change for 355](https://github.com/AItoBit/formal-conjectures/commit/6f166bda61ee279cc72330856a16c2045d9df4a9) cites OpenAI family 007. The branch was read back and its non-comment text was unchanged. Third-party #9462 covers other variants. This reference proposal lacks the upstream build and human review needed for submission under the [project](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib](https://leanprover-community.github.io/contribute/index.html) conventions. No new PR. No changes affecting the [prior register](../060/decisions.csv) surfaced in the two upstream delta searches since 13:35 UTC.

Next pending local IDs are 360–364.
