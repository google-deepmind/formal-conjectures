# Batch 071 · Local IDs 405–409

20 December 2026 · [Prior review](../070/README.md) · [Results](../../RESULTS.md)

Desai gives an external negative answer for 406. The remaining four questions have partial results.

| ID | Evidence | Submission decision |
|---|---|---|
| [405](405.md) | A binary residue constraint and complete exclusion for exponents 2–256. | The third-party statement already exists. The congruence permits lifting. · [Related PR #4790](https://github.com/google-deepmind/formal-conjectures/pull/4790) |
| [406](406.md) | Desai Corollary 1.3, dependent on the announced strong Bombieri–Lang proof. | AItoBit citation already open. No full local formalization. · [Related PR #10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) |
| [407](407.md) | Exact harmonic trees through p = 31. | Third-party inclusion merged, no universal extinction proof. · [Related PR #10786](https://github.com/google-deepmind/formal-conjectures/pull/10786) |
| [408](408.md) | Two finite filters and 241 harmonic primes through 5000. | Third-party inclusion only. Unboundedness missing. · [Related PR #9475](https://github.com/google-deepmind/formal-conjectures/pull/9475) |
| [409](409.md) | A gap identity and 190 composite certificates. | Third-party statement. The sieve cannot settle infinitude. · [Related PR #1123](https://github.com/google-deepmind/formal-conjectures/pull/1123) |

[Six older PR decisions and a finite replay for ID 209](earlier.md). Only the harmonic module changed relative to the pinned files among these four modules. Its target predicates are unchanged. The non-draft status of #10923 was checked, with no edit. Third-party #10393 covers a separate file. See [the previous conditional build](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50603878117).

[Replay](replay.sh) from this directory with Python 3 and assertions enabled. [Recorded output](../../checks/finite071.log). No new Lean target or axiom audit is claimed. No locally verified complete upstream proof or independent openai/math contribution. Searches include drafts and closed PRs. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
