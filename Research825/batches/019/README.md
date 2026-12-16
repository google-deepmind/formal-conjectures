# Batch 019 · Green 69, 70 and 72

16 December 2026 · [Previous](../018/README.md) · [Queue](../state.json)

| ID | Status and scope | Exact checks |
|---|---|---|
| [097](097.md) | External affirmative answer on cubic concentration. Quantitative consequence conditional on Sarkar | [Rich pairs](rich.py) |
| [098](098.md) | External affirmative answer via a ten-point transfer. Six supporting Lean declarations | [Incidence counts](cubic.py) |
| [099](099.md) | External affirmative answer on visibility. Alternative deduction under the cubic theorem | [Visibility](visible.py) |
| [100](100.md) | Partial. Proposed construction for every N ≥ k when k ≥ 50,000,001. Classification open | [Constants and blocks](grid.py) |
| [101](101.md) | Partial. A density gap for the union of two modular conics at large prime sizes | [Projection tests](triples.py) |

The two December preprints by Sarkar are [2612.21250](https://arxiv.org/abs/2612.21250) and [2612.20478](https://arxiv.org/abs/2612.20478). Their statements and the transfers were reviewed here. The underlying proofs have not been independently certified. The grid arguments are written proposals requiring further scrutiny. The finite computations do not certify any asymptotic assertion. No upstream submission or priority claim.

From the root run `lake build`, `lake env lean batches/019/Transfer19.lean`, `sh batches/019/replay.sh` and `python3 check_index.py`. See [model and hypotheses](Transfer19.md), [axiom audit](../../checks/Transfer19.json) and [finite replay output](../../checks/finite019.log). The upstream source modules for Green 69, 70 and 72 matched the pinned copies.

Next IDs are 102–106.
