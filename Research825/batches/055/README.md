# Batch 055 · Local IDs 325–329

16 December 2026 · [Previous review](../054/README.md) · [Results](../../RESULTS.md)

All four catalog source blobs matched upstream. Each linked report records the submission decision, third-party work, tests and remaining obligations.

| ID | Evidence | Submission decision |
|---|---|---|
| [325](325.md) | [Upper sieve and conditional mean](balanced.py) | No lower bound proving infinitude. |
| [326](326.md) | [Asymmetric admissible patterns](order.py) and [weighted gaps](Balance55.md) | Simultaneous primality still required on this route. |
| [327](327.md) | [Variation of local factors](horn.py) | No general prime-value asymptotic. |
| [328](328.md) | [External Beal theorem and search](beal.py) | Third-party [10589](https://github.com/google-deepmind/formal-conjectures/pull/10589) covers the reference. |
| [329](329.md) | [External discrepancy theorem and unbiased rounding](rounding.py) | No locally compiled transfer or matching formal certificate. |

The local Lean 4.16.0 build and [ten named checks](../../checks/Balance55.json) passed for the standalone order model. [Replays](replay.sh) agreed with the [recorded output](../../checks/finite055.log). External proof libraries were not rebuilt.

AItoBit fork proposals [327](https://github.com/AItoBit/formal-conjectures/commit/f0807c97b96460472283f4e2a86b8d44f9a11a20) and [329](https://github.com/AItoBit/formal-conjectures/commit/ab1e90fca1264a7b55921f04d1b754a677cbbaee) concern documentation. Both were read back, with identical Lean text after removing comments. Neither was built with the upstream toolchain. The [contribution rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) also adopt [human-written PR descriptions](https://mathlib.org/contribute/index.html). No new PR to either upstream. Both PR update searches since 13:03 UTC returned no changes to the earlier dispositions in 054.

Next pending local IDs are 330–334.
