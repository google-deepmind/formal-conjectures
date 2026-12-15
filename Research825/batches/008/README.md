# Batch 008 · Green 31 and 32

15 December 2026 · [Previous batch](../007/README.md) · [Queue](../state.json) · [Index](../../index.csv)

All five entries are partial. The [Green 31](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/GreensOpenProblems/31.lean) and [Green 32](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/GreensOpenProblems/32.lean) source files agree with the pinned versions. The local IDs below refer to separate declarations.

| ID | Progress | Remaining question |
|---|---|---|
| [041](041.md) | Second moments exclude large intervals of Singer and Bose–Chowla parent sizes at three test inputs | Does the excess over the square root diverge for all sufficiently large inputs? |
| [042](042.md) | A Fourier argument forces positive fractional losses when transferring near-perfect cyclic sets to distinct nearby moduli | Can one construct the sets directly at all large primes? |
| [043](043.md) | A lift through an elementary abelian kernel, including non-split examples | Does the one-percent bound hold for every finite abelian group? |
| [044](044.md) | Systematic quadratic encoders cannot achieve rate 0.51 asymptotically | Unrestricted binary Sidon codes |
| [045](045.md) | Probabilistic obstruction through 2¹³⁷ and a sufficient condition using two differences | Does every sufficiently large prime admit the claimed guarantee for all sets? |

## Verification

Run the following from the project root.

```sh
lake build
lake env lean batches/008/SidonLift.lean
python3 check_index.py
sh batches/008/replay.sh
python3 batches/008/adjacent.py
```

[Five computational checks](../../checks/finite008.log) also run in the [standard replay](../../checks/replay.log). The [additional adjacent-modulus search](../../checks/adjacent008.log) is separate. Use Python 3.10+ without optimization. Three declarations in [SidonLift](SidonLift.lean) compiled with Lean 4.16.0 and [reported no axioms](../../checks/SidonLift.json). These are indexed auxiliary lemmas. The upstream Mathlib statements and the analytic proofs were not compiled.

We checked the statement text and quantifiers, searched literature and PRs, and recorded a failed route and next obligation in each note. The nearby-modulus argument was separately reviewed after removing a Fourier hypothesis. The dependency audit leaves all five general targets open here. The notes claim neither priority nor exhaustive literature coverage. No submission to either upstream repository follows from this batch.

Next in the queue are IDs 046–050.
