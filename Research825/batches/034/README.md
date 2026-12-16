# Batch 034 · Symbol length, convex grids and Auslander–Reiten

16 December 2026 · [Previous](../033/README.md) · [Queue](../state.json) · [Submission register](Review.md)

| ID | Result | Exact experiment | Submission review |
|---|---|---|---|
| [217](217.md) | Written negative answer modulo two, using Perry and Matzri. Length four over rational four-space, with an iteration. | [Formal series](symbols.py) | [5546](https://github.com/google-deepmind/formal-conjectures/pull/5546) states the question. No matching verified formal transfer or public certificate identified. |
| [218](218.md) | External upper bound, sharp planar example and margin | [Lattice triangles](convex.py) | [8685](https://github.com/google-deepmind/formal-conjectures/pull/8685) already proposes the answer. |
| [219](219.md) | External upper bound, matching binary construction for n at least two | [Strict supports](binary.py) | Same third-party proof proposal by wiseguy325. The lower bound alone cannot certify this upper bound. |
| [220](220.md) | Partial global criterion from socle layers and a rank-one test | [Matrix products](globalar.py) | [5440](https://github.com/google-deepmind/formal-conjectures/pull/5440) introduces the question. [8612](https://github.com/google-deepmind/formal-conjectures/pull/8612) treats normal rings. Positive-depth cases remain. |
| [221](221.md) | Partial Artinian length bound and a degree-one false positive | [Presentations](localar.py) | [7726](https://github.com/google-deepmind/formal-conjectures/pull/7726) concerns the Artin algebra variant. The new example fails the required second vanishing. |

All three source files matched the indexed blobs. The [checkerboard cut obstruction](Grid34.md) is a standalone Lean result with a written geometric reduction. It does not certify the external upper bounds. The index-eight input in 217 is from a preprint. The series experiment does not test the existence of the division algebra. The lower bound also strengthens the degree-two special case in [214](../033/214.md) without computing its maximum.

No new PR to either upstream. The [DeepMind proof policy](https://github.com/google-deepmind/formal-conjectures/blob/main/PROOFS.md) excludes submitting an informal disproof of an open research problem. Perry's theorem alone concerns a different field. The OpenAI Artin algebra proof does not address these commutative statements. Targeted searches of openai/math found no matching submission for these results.

Run `lake build`, `lake env lean batches/034/Grid34.lean`, `sh batches/034/replay.sh` and `python3 check_index.py` from the root. See [nine axiom lists](../../checks/Grid34.json) and [exact output](../../checks/finite034.log). The combined log incorporates separately executed replays. Next IDs are 222–226.
