# Batch 050 · Local IDs 300–304

16 December 2026 · [Prior review](../046/Review.md) · [047](../047/README.md) · [048](../048/README.md) · [049](../049/README.md) · [Results](../../RESULTS.md)

The three upstream files match the catalog blobs. Three exact external answers belong to one abc formalization. The other two IDs remain partial.

| ID | Evidence and replay | Submission review on 16 December |
|---|---|---|
| [300](300.md) | [65,536 finite graphs](ccc.py) and a necessary branching condition. | No full cardinal bound. [4619](https://github.com/google-deepmind/formal-conjectures/pull/4619) added the question. |
| [301](301.md) | [Exact height exclusions](zagier.py) at four weights and propagation of any dimension deficit. | [3815](https://github.com/google-deepmind/formal-conjectures/pull/3815) added the statement. Unbounded relations remain. |
| [302](302.md) | [Sparse search](hits.py) finds eight ordered hits at ε=1/2 through 100 million. | External result. Reference proposed in [10402](https://github.com/google-deepmind/formal-conjectures/pull/10402). |
| [303](303.md) | [Optimal multiplier](constant.py) and infinitely many slope changes. | Same external source and PR. No new proof submission. |
| [304](304.md) | [Distinct quality levels](quality.py) and a bound on collisions. | Same external source and PR. No new proof submission. |

All PRs linked in this table are third-party contributions. The abc reference is bibliographic. For all three IDs the theorem signatures and both definitions agree after whitespace normalization with the challenge and solution sources in [OpenAI's repository](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/383.md). [Sutherland](https://math.mit.edu/~drew/abc/) reports successful independent checks. No independent local build or matching Palomar record confirmed. No new PR. Both upstream update searches since 06:21 UTC showed no change to the prior review. Earlier documentation proposals still need upstream builds and human descriptions.

Two [finite replays](replay.sh) agreed with [the log](../../checks/finite050.log). The local project built on Lean 4.16.0. [Nine named declarations](../../checks/Power50.json) in the [rational-exponent reduction](Power50.md) have only standard dependencies. These establish equivalences and a cutoff given a bound, without producing the abc multiplier.

Next pending local IDs are 305–309.
