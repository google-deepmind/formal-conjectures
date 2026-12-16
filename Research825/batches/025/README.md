# Batch 025 · Green 100 and Birch and Swinnerton-Dyer

16 December 2026 · [Previous](../024/README.md) · [Queue](../state.json)

| ID | Partial result | Reproducible check |
|---|---|---|
| [127](127.md) | Logarithmic dimension obstruction for unitary models of Higman's group | [Spectra and permutations](hyper.py) |
| [163](163.md) | Weak BSD in two multiquadratic examples of ranks two and four using rational twists and external theorems | [Coefficient bounds](number.py) |
| [164](164.md) | Strong BSD transfer from three proper extensions using an external theorem and assuming the extension cases | [Tetrahedral actions](quotient.py) |
| [165](165.md) | Written rank-two calculation for 389.a1 via descent and a single sign change of a modular form | [Bernstein coefficients](rank.py) |
| [166](166.md) | Selmer filter passing 1,037 of 1,611 Legendre parameters, conditional on the cited low-corank result for the strong BSD conclusion | [Local restrictions](strong.py) |

All five full targets remain unresolved here. The finite checks cover only parts of the arguments. We did not independently verify the cited low-corank preprint or submit upstream changes.

The Green 100 file matched the pinned source. Compared with the pinned BSD module, the [upstream version](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Millennium/BSD.lean) uses an explicit finite generation instance in the strong statements in place of a local Mordell–Weil instance. See [PR 10342](https://github.com/google-deepmind/formal-conjectures/pull/10342). The weak statements are unchanged. The inventory retains the pinned targets.

Run `lake build`, `lake env lean batches/025/Twists25.lean`, `sh batches/025/replay.sh` and `python3 check_index.py` from the root. See [character inversion](Twists25.md), the [axiom audit](../../checks/Twists25.json) and [finite checks](../../checks/finite025.log). The combined log incorporates separately executed replays.

IDs 128–162 already have earlier reviews. The next pending IDs are 169, 170, 171, 179 and 180.
