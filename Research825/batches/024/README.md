# Batch 024 · Green 97, 98 and 100

16 December 2026 · [Previous](../023/README.md) · [Queue](../state.json)

| ID | Partial result | Experiment |
|---|---|---|
| [122](122.md) | Large-deviation cutoff for diagonal collisions in a random permutation | [Attack histograms](queens.py) |
| [123](123.md) | Rational enclosure of the ordinary queens entropy constant using Simkin's theorem | [Continuous certificate](entropy.py) |
| [124](124.md) | Asymptotic freeness under affine board symmetries and a sharp exceptional exponent | [Orbit counts](torus.py) |
| [125](125.md) | Uniform superquadratic lower bound by a degree adjustment of composed quintic forms | [Parity certificates](degree.py) |
| [126](126.md) | A quantitative residue obstruction for a necessary permutation model of soficity | [Finite permutations](sofic.py) |

All upstream modules matched the pinned copies. The arithmetic computations check specific parts of the written arguments. None of the five full questions is certified. No upstream submission.

Run `lake build`, `lake env lean batches/024/Torus24.lean`, `sh batches/024/replay.sh` and `python3 check_index.py` from the root. See the [Lean factorization](Torus24.md), [axiom audit](../../checks/Torus24.json) and [finite checks](../../checks/finite024.log). The combined log incorporates separately executed replays.

Next IDs are 127, 163, 164, 165 and 166. Intervening IDs already have earlier reviews.
