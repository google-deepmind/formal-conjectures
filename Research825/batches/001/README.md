# Batch 001 · Green’s problems · 15 December 2026

[All records](../../index.csv) · [Queue](../state.json) · [Repository](../../README.md)

| ID | Outcome | What was checked |
|---|---|---|
| [005](005.md) | Partial | A finite-state potential bounds Ulam upper density by 9/32. The positive lower bound is missing. |
| [006](006.md) | External affirmative | OpenAI's quantitative progression theorem implies the logarithmic saving. The reciprocal-sum route gives a second deduction. [PR 9398](https://github.com/google-deepmind/formal-conjectures/pull/9398) already discusses this result. |
| [007](007.md) | Partial | The maximum in dimension two over the field of five elements is 11. A variance argument gives at most 49 in dimension three. |
| [008](008.md) | Partial | A written counting argument and verified arithmetic cover groups of order at most 72 at densities strictly below 1/4. |
| [009](009.md) | External negative | Cinna Davis's project reports a construction beating any fixed power. The implication is conditional on that external work. [PR 10592](https://github.com/google-deepmind/formal-conjectures/pull/10592) proposes a reference and keeps the open tag. |

## Checks

From the repository root, run `sh verify.sh` for Lean and the finite replays, then `python3 check_index.py` for the index, audit digests and queue. [Replay output](../../checks/replay.log) and the [ladder](../../checks/LadderBound.json) and [progression](../../checks/RuzsaTransfer.json) reports give the scope. The external projects for 006 and 009 have not been rebuilt here. The optional receipt check for 009 requires a separate pinned checkout.

## Continuation

The [queue](../state.json) advances in the export's ordering, using pending records first and then unfinished partial or first-pass records. A complete pass restarts only for records without a proposed answer. The next batch starts with 010 and 011, two distinct variants of Green 13. Check each definition independently against the external source in 009. Rows 012–014 concern van der Waerden numbers. Check overlapping pull requests, including [8073](https://github.com/google-deepmind/formal-conjectures/pull/8073), before proposing changes.

Run `python3 batches/queue_state.py` to check the queue. After preparing the next batch directory, individual notes and index changes, run `python3 batches/queue_state.py --complete 10 11 12 13 14` for batch 002. Include the state file in the same commit as the evidence. Never advance on a failed upload without reconciling the published state.
