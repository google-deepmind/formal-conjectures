# Batch 023 · Green 87, 88, 92 and 96

16 December 2026 · [Previous](../022/README.md) · [Queue](../state.json)

| ID | Scope | Experiment |
|---|---|---|
| [117](117.md) | Partial. Tripling controls oscillation, and fixed multiplicative separations give eventual strict decrease | [Phase constants](phase.py) |
| [118](118.md) | External affirmative answer. Single-scale derivation following Sato | [Comparable triples](triples.py) |
| [119](119.md) | Partial. Exact deterministic trace minima through length four | [Decoder certificates](traces.py) |
| [120](120.md) | Partial. A sufficient condition for analyticity via differences of large spectra | [Mixed moments](analytic.py) |
| [121](121.md) | Partial. A signed binary sufficient condition for decomposition | [Residues](sidon.py) |

All upstream modules matched the pinned copies. The proof linked in PR 9141 was not rebuilt locally. No duplicate submission.

Run `lake build`, `lake env lean batches/023/Sidon23.lean`, `sh batches/023/replay.sh` and `python3 check_index.py` from the root. See the [Lean residue criterion](Sidon23.md), [axiom audit](../../checks/Sidon23.json) and [finite checks](../../checks/finite023.log). The combined log incorporates separately executed replays.

Next IDs are 122–126.
