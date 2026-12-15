# Batch 004 · Green 14, 16 and 17 · 15 December 2026

[Queue](../state.json) · [Stable inventory](../../index.csv) · [Previous batch](../003/README.md)

All five rows remain **partial**. Row 021 already has a separate partial record and remains eligible after pending rows. The strongest counting result in this batch concerns 024. It uses no symmetry assumption on the set.

| ID | Verified progress | First missing result |
|---|---|---|
| [020](020.md) | Lower bound 827, a shift obstruction and finite exclusions at every insertion slot | Upper bound or counterexample on 827 points |
| [022](022.md) | A trit construction of exponent log(3)/log(169) and an upper constant below 5.799 for the limiting upper ratio of the cube to N | Reach exponent 1/3 up to vanishing loss or disprove it |
| [023](023.md) | Exact restricted maxima 14 and 36 in dimensions 3 and 4, upper bound 106 in dimension 5 | Matching asymptotic bounds |
| [024](024.md) | Counting for density above 371/675 via a 25-line parity certificate and Fourier analysis | Arbitrary fixed positive density |
| [025](025.md) | Lift ordinary caps by summing pairs of coordinates. A verified example has 1,620 points in dimension 8 | Decide whether the growth rate is strictly below 3 |

## Verification boundaries

Run `sh verify.sh` and `python3 check_index.py` from the repository root. See the [replay](../../checks/replay.log). The longer [020 computation](repair28.log) was run separately and can be repeated with `python3 batches/004/waerden28.py --repair`. The finite searches and written proofs are distinct from the kernel checks.

Lean 4.16.0 checked eleven named results in [Mask28](../../checks/Mask28.json), [ZhaoTrits](../../checks/ZhaoTrits.json), [OddLines](../../checks/OddLines.json) and [PairLift](../../checks/PairLift.json). [Lean 4.35.0](../../checks/Batch004435.log) checked the four sources separately. Dependencies are confined to propext, Classical.choice and Quot.sound. The upstream Lean 4.34.1 Mathlib project was not built here. None of the four modules claims an entire upstream declaration.

## Sources and status

We compared the pinned definitions with the source blobs for [14](https://github.com/google-deepmind/formal-conjectures/blob/8e40629163e99a3f23f0a840aa5d5b9ba4351752/FormalConjectures/GreensOpenProblems/14.lean), [16](https://github.com/google-deepmind/formal-conjectures/blob/8e40629163e99a3f23f0a840aa5d5b9ba4351752/FormalConjectures/GreensOpenProblems/16.lean) and [17](https://github.com/google-deepmind/formal-conjectures/blob/8e40629163e99a3f23f0a840aa5d5b9ba4351752/FormalConjectures/GreensOpenProblems/17.lean). All three matched the index. The case notes distinguish prior literature, computations and local deductions. Searches included three Undermind queries with twelve results each and targeted primary-source and PR checks. No priority claim is made.

[PR 9594](https://github.com/google-deepmind/formal-conjectures/pull/9594) already addresses the 020 lower bound. [PR 5724](https://github.com/google-deepmind/formal-conjectures/pull/5724) corrected the Zhao convention. [PR 7867](https://github.com/google-deepmind/formal-conjectures/pull/7867) introduced the Green 17 declarations. We found no eligible complete contribution to submit to either upstream repository.
