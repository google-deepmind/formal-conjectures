# Batch 016 · Green 58–62

16 December 2026 · [Previous](../015/README.md) · [State](../state.json) · [Round audit](../round1/README.md)

| Local ID | Problem | Result |
|---|---|---|
| [082](082.md) | Green 58 | Partial. A large intersection with an integral quadratic image suffices on one side |
| [083](083.md) | Green 59 | External positive. Howe, Huffman, Kohlmeyer and Kruer, with a local transfer to simultaneous bounds |
| [084](084.md) | Green 60 | Partial. A divisibility constraint on many differences in a set of squares with small doubling |
| [085](085.md) | Green 61 | Partial. Structured pieces and sparse exceptions in additive bases for the squares |
| [086](086.md) | Green 62 | Partial. A common extra prime for almost all moduli in a dyadic interval |

The five [source modules](https://github.com/google-deepmind/formal-conjectures/tree/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/GreensOpenProblems) matched the inventory. [Three Lean checks](../../checks/SmoothTransfer.json) verify an abstract transfer for 083. The external proof and precise Mathlib bridge were not rebuilt. No upstream PR is proposed for these reports. Literature and PR checks are selective.

Run `lake build`, `lake env lean batches/016/SmoothTransfer.lean`, `sh batches/016/replay.sh` and `python3 check_index.py`. See the [finite log](../../checks/finite016.log). The combined log uses the final build and the default suite through batch 014 followed by separate replays of 015 and 016.

Next local IDs are 087–091.
