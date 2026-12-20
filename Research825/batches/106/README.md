# Batch 106 · Local IDs 581–585

20 December 2026 · [Prior review](../105/README.md) · [Results](../../RESULTS.md)

Five partial results including a dimension polynomial, a finite character sum and three amplitude tests.

| ID | Evidence | Submission decision |
|---|---|---|
| [581](581.md) | Exact finite character sum and four leading dimension terms. | No closed-form claim. · [Related PR #4014](https://github.com/google-deepmind/formal-conjectures/pull/4014) |
| [582](582.md) | Effective bridge and shared-edge enclosures, plus a 16,268-state upper certificate. | No closed value at d≥2. · [Related PR #4014](https://github.com/google-deepmind/formal-conjectures/pull/4014) |
| [583](583.md) | Power-normalized two-arm criterion with a reverse error estimate. | Planar and cubic limits missing. · [Related PR #8375](https://github.com/google-deepmind/formal-conjectures/pull/8375) |
| [584](584.md) | Log-normalized pair criterion and a susceptibility countermodel. | AItoBit bibliographic correction, open. · [Related PR #10984](https://github.com/google-deepmind/formal-conjectures/pull/10984) |
| [585](585.md) | Transfer via an iterated mean of mixed second differences. | No joint limit. · [Related PR #4014](https://github.com/google-deepmind/formal-conjectures/pull/4014) |

**Scope.** The inventory fixes integer lattices in 581–584 and compares two planar graphs in 585. Neither answer placeholder has been used as evidence. [581](581.md) gives a finite formula with a growing number of summation variables and [582](582.md) gives convergent bounds. Neither claims a closed evaluation. The Lean checks below concern only the empty walk, positive lengths in dimension zero and the zero connective constant. The new criteria in [583](583.md) and [584](584.md) both use dyadic inversion. The first requires a power normalization, the second a slowly varying one. The cross-lattice transfer in [585](585.md) needs both a square-lattice amplitude and a separate limit. Finite tests do not supply them. Agents rota104, row104 and rud104 contributed to 583–585, respectively.

**Submission audit.** Both upstreams searched, including drafts and closed PRs. Third-party [#4014](https://github.com/google-deepmind/formal-conjectures/pull/4014) introduced the module, the merged [#10647](https://github.com/google-deepmind/formal-conjectures/pull/10647) addresses small counts, and [#8375](https://github.com/google-deepmind/formal-conjectures/pull/8375) concerns a different file on the square lattice. AItoBit's #7077 is on Erdős 528. No solution PR is justified by any of these five reports, and no separate OpenAI change was identified.

**Reference correction for 584.** [Patch](584-reference.patch) replaces A001413 with A010575, whose counts agree at every length from 0 to 12. [Reference-only build](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50681812013) passed on the pinned live revision. [AItoBit commit](https://github.com/AItoBit/formal-conjectures/commit/8bec641e47dba87645dda3167d77f9d2f849db10). AItoBit's [#10984](https://github.com/google-deepmind/formal-conjectures/pull/10984) was confirmed open and non-draft on 20 December 2026. It changes only one reference in the module documentation. No mathematical claim or status is changed.

[Boundary.lean](Boundary.lean) passed [CI 50682396115](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50682396115).

```
2026-12-20T21:34:18.3542696Z 'Batch106.emptyWalk' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T21:34:18.3543349Z 'Batch106.isolated' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T21:34:18.3544138Z 'Batch106.zeroConstant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite106.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and e93ae72c224b7bcab07254724846a14fb5a1ee9e. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. One bibliographic PR opened. No solution PR or upstream merge claimed. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
