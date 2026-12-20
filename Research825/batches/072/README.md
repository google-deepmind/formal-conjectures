# Batch 072 · Local IDs 410–414

20 December 2026 · [Prior review](../071/README.md) · [Results](../../RESULTS.md)

Checked a shortest-edge bound, prime-square columns and a quintic sieve. ID 414 has an external proof claim.

| ID | Evidence | Submission decision |
|---|---|---|
| [410](410.md) | No repeated factor at primes up to 50000. | No bound on all possible divisors. · [Related PR #1123](https://github.com/google-deepmind/formal-conjectures/pull/1123) |
| [411](411.md) | No perfect cuboid of shortest edge at most 5000. | Finite exclusion only. · [Related PR #10686](https://github.com/google-deepmind/formal-conjectures/pull/10686) |
| [412](412.md) | Four-dimensional search with unrestricted larger sides. | Neither a four-clique nor an unbounded exclusion. · [Related PR #176](https://github.com/google-deepmind/formal-conjectures/pull/176) |
| [413](413.md) | An explicit minimum-edge bound in every dimension. | Restriction to subdimensions does not prove existence. · [Related PR #10686](https://github.com/google-deepmind/formal-conjectures/pull/10686) |
| [414](414.md) | Asiryan v2 Theorem 1 reports irreducibility. Independent checks cover 39894 pairs and selected appendix identities. | Rank bound and completeness not independently replayed. Issue and human review outstanding. · [Related PR #1850](https://github.com/google-deepmind/formal-conjectures/pull/1850) |

The pinned EulerBrick and Euclid targets agree with their live declarations. The Palomar link on the conditional cuboid implication does not discharge its premises. Scripts require SymPy 1.14. Third-party #10686 covers classical congruences, #1850 introduced polynomial statements, #10653 concerns a conditional result. No corresponding complete openai/math change. Source coverage and PR checks include Asiryan, EulerBrick, CuboidTwo, 2610.25319 and the earlier Euclid searches.

[Replay](replay.sh) from this directory with Python 3 and assertions enabled. [Recorded output](../../checks/finite072.log). See the dimension audit in [413](413.md). No locally verified complete upstream proof or independent openai/math contribution. Searches include drafts and closed PRs. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
