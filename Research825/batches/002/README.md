# Batch 002 · Green 13 and 14 · 15 December 2026

[Queue](../state.json) · [Index](../../index.csv) · [Previous batch](../001/README.md)

Four questions have answers reported by external projects. The local verification covers specific implications, constructions and searches. It does not certify the four upstream answers in full.

| ID | Disposition | Result and verification boundary |
|---|---|---|
| [010](010.md) | External negative | Davis's construction at exponent $C+1$ rules out each real $C$. Lean checks a discrete reduction for an unbounded family of exponents. |
| [011](011.md) | External affirmative | Davis's integer coloring implies the required palette bound. Lean checks the finite conversion and separately proves a construction with $3^s$ colors through $22^s$. |
| [012](012.md) | External affirmative | Kitamura's explicit coloring has a later fixed board at $r=177147$. The local replay checks every red triple condition and 16 of 354,296 possible blue differences. |
| [013](013.md) | External affirmative | Nahmias reports $W(3,21)=416$. Lean checks the lower bound here. The upper bound relies on an external SAT computation. |
| [014](014.md) | Partial | Lean verifies $W(3,22)\ge464$ in a standalone model. A good 464-word would need at least 32 reds and must lie outside the checked insertion neighbourhoods. Its existence remains undecided here. |

## Reproduce

From the repository root, run `python3 check_index.py` and `sh verify.sh`. For the longer density search run `FULL_DENSITY=1 sh verify.sh` instead. It compares the complete C++ output with [the enumeration log](../../checks/threshold.log). The [routine replay](../../checks/replay.log) includes the two progression masks, alternative endpoint enumeration, Hamming search, board tests, character normalization checks and cyclic products. The board test uses a sample of differences by design.

The five new modules compiled with the pinned standalone Lean 4.16.0 and in a separate Lean 4.35.0 check. [MixedMasks](../../checks/MixedMasks.json), [RedDensity](../../checks/RedDensity.json), [GreenTransfer](../../checks/GreenTransfer.json), [Cyclic22](../../checks/Cyclic22.json) and [RedTransfer](../../checks/RedTransfer.json) give the named 4.16.0 reports. The project requires no extra axioms or proof placeholders in its checked sources. The upstream Lean 4.34.1 Mathlib environment and external projects were not built jointly.

## Evidence and scope

The pinned [Green 13](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/GreensOpenProblems/13.lean) and [Green 14](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/GreensOpenProblems/14.lean) blobs matched the index at review. Literature screening included three targeted Undermind queries returning 36 distinct keys and a closer check of six abstracts. This was a targeted source audit, not a systematic full-text review. The case notes link the primary declarations, witnesses and author reports. No priority claim is made for the local finite bounds.

[PR 10592](https://github.com/google-deepmind/formal-conjectures/pull/10592) covers the related density reference. [PR 8073](https://github.com/google-deepmind/formal-conjectures/pull/8073) and [PR 7702](https://github.com/google-deepmind/formal-conjectures/pull/7702) address 012 and 013. All three were open on 15 December. No new upstream submission was made. The independent lower bounds are already recorded upstream, and 014 lacks a full upper bound.

Next IDs 015–019 concern $W(3,r)$ for $23\le r\le27$. The [mask verifier](MixedMasks.lean) is reusable after checking each source word and length. Separate the lower certificate from any claimed upper refutation.
