# Batch 010 · Green 37–39

15 December 2026 · [Previous](../009/README.md) · [Queue](../state.json) · [Index](../../index.csv)

| Local ID | Target | Status and result |
|---|---|---|
| [051](051.md) | Green 37 eventual equality | Written answer by integer digit extraction, also counting optimal marked tuples up to translation |
| [052](052.md) | Green 37 theta class | Written probability formula with two-sided bounds and an asymptotically equivalent variant |
| [053](053.md) | Green 37 limiting loss | Partial lower powers at explicit lengths |
| [054](054.md) | Green 38 upper | Partial bound for biased blocks and an obstruction from masking |
| [055](055.md) | Green 39 | Partial exclusion of low-complexity adaptive translate rules |

The two written formulas meet the literal signatures. Both still require large finite sums. Neither evaluates a simple growth exponent or settles arithmetic Kakeya. The cut in 051 and the probabilistic comparison in 052 are separate from the connected search in batch 009. No claim of priority is made.

The Git blob IDs for [37, 38 and 39](https://github.com/google-deepmind/formal-conjectures/tree/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/GreensOpenProblems) matched the original index. Related PRs and primary papers are linked in the catalog and individual reports. The literature and PR searches are not exhaustive. No upstream submission was made.

From the root run `lake build`, `lake env lean batches/010/APBlocks.lean`, `sh batches/010/replay.sh` and `python3 check_index.py`. See [exact outputs](../../checks/finite010.log), [seven named axiom checks](../../checks/APBlocks.json) and [Lean scope](052-lean.md). Lean 4.16.0 checks structural bounds on the list encoding. The probability, counting and projection arguments and the upstream Mathlib transfer remain written mathematics. The next local IDs are 056–060.
