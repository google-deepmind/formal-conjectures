# Batch 026 · Smooth spheres, complexity, zeta functions and quantum spectra

16 December 2026 · [Previous](../025/README.md) · [Queue](../state.json)

| ID | Result | Exact check |
|---|---|---|
| [169](169.md) | Partial coverage of smooth dimensions using periodic families | [Residue classes](spheres.py) |
| [170](170.md) | The unary criterion with effective repeated coverage amounts to a tally separation in the standard machine model. P versus NP remains open here | [Finite truth tables](tally.py) |
| [171](171.md) | External affirmative claim by OpenAI. Separate low-height bounds for nine fields | [Rational estimates](strip.py) |
| [179](179.md) | Sharp absolute PPT test on a two-parameter slice, with two sufficient orientation conditions for separability | [Product decompositions](ppt.py) |
| [180](180.md) | External affirmative result by Yang. Additional restrictions on phases and on rational rays | [Residue profiles](sic.py) |

All five source modules matched the pinned files on comparison. External status means the statements and linked sources were inspected. Neither external development was rebuilt here. Upstream PRs already cover the two references. No new submission.

The ten local Lean checks concern a Gaussian-integer obstruction and a Gram matrix identity. See [derivation and scope](Gram26.md), [axiom audit](../../checks/Gram26.json) and [finite checks](../../checks/finite026.log). Run `lake build`, `lake env lean batches/026/Gram26.lean`, `sh batches/026/replay.sh` and `python3 check_index.py` from the root. The combined log incorporates separately executed replays.

IDs 172–178 were reviewed earlier. Next are 181–185.
