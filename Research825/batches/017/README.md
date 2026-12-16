# Batch 017 · Green 64–67

16 December 2026 · [Previous](../016/README.md) · [Queue](../state.json) · [Results](../../RESULTS.md)

| ID | Question | Result and proof boundary |
|---|---|---|
| [087](087.md) | Green 64, p minus one | External inputs. The written parity reversal uses both twists of OpenAI's estimates. The opposite sign alone is insufficient. |
| [088](088.md) | Green 65 | External answer by OpenAI. A [standalone packing argument](Steps17.md) gives a conditional count of pairs. |
| [089](089.md) | Green 66 | Partial. Local exceptional measure estimate, with possible isolated failures. |
| [090](090.md) | Green 67 | Partial. Exact minimum for k = 2 and p = 3, and a counting obstruction. |
| [091](091.md) | Green 67, linear order | Partial. A quadratic degree delay is necessary when k = p−1. |

All four [modules](https://github.com/google-deepmind/formal-conjectures/tree/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/GreensOpenProblems) matched the export. An independent pass checked the change of projector and the local mean-square reasoning. The external analytic proofs were not rebuilt. The PR search was selective. [PR 8512](https://github.com/google-deepmind/formal-conjectures/pull/8512) already addresses 088. No upstream submission was made.

Run `lake build`, `lake env lean batches/017/Steps17.lean`, `sh batches/017/replay.sh` and `python3 check_index.py` from the root. See [nine Lean checks](../../checks/Steps17.json) and [exact results](../../checks/finite017.log). The combined log uses the previous suite, the new build and the batch run separately.

Next IDs are 092–096.
