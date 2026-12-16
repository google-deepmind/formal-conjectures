# Batch 036 · Finite groups, lattice triangles and De Giorgi

16 December 2026 · [Previous](../035/README.md) · [Queue](../state.json) · [Earlier review by ID](../034/Review.md)

All three modules matched the indexed Git blobs. Two external affirmative answers and three partial results. The external answers below are reported from papers. No new complete Lean proof is claimed.

| ID | Evidence | Replay | Submission decision on 16 December |
|---|---|---|---|
| [227](227.md) | Damele's preprint and a symmetric quotient obstruction | [Class masses](group.py) | AItoBit's [10663](https://github.com/google-deepmind/formal-conjectures/pull/10663) cites the claim only. The classification and external computations remain unverified here. |
| [228](228.md) | Uniform bound on the contribution of large square divisors | [Gram triples](triangles.py) | [8168](https://github.com/google-deepmind/formal-conjectures/pull/8168) introduced the question. No convergence proof at fixed square part. |
| [229](229.md) | Annular slope criterion | [Cutoff weights](shells.py) | [9379](https://github.com/google-deepmind/formal-conjectures/pull/9379) already discusses the unverified endpoint. The annular condition remains unproved. |
| [230](230.md) | Two external proofs in dimension four and a shifted-profile calculation | [Quadratic shifts](fronts.py) | The same third-party PR already proposes the status change. |
| [231](231.md) | Reduction to volumes on a subsequence at either end | [Phase inequalities](phase.py) | The same PR retains the open tag. The volume hypothesis is missing. |

[Transfer audit](Transfer.md) distinguishes the papers' hypotheses and [nine Lean lemmas](Level36.md) handle the abstract level sets. No duplicate of Wentao Li's status PR or matching contribution to openai/math was identified for submission. For the prior batch, AItoBit's bibliographic [10662](https://github.com/google-deepmind/formal-conjectures/pull/10662) for 222 and 225 passed the [Lean build](https://github.com/google-deepmind/formal-conjectures/actions/runs/49716682175) and was marked ready. Neither bibliographic change certifies a conjecture.

Run `lake build`, `lake env lean batches/036/Level36.lean`, `sh batches/036/replay.sh` and `python3 check_index.py` from the root. See [axiom lists](../../checks/Level36.json) and [finite output](../../checks/finite036.log). The combined log incorporates separately executed replays.
Next IDs are 232–236.
