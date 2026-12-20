# Batch 073 · Local IDs 415–419

20 December 2026 · [Prior review](../072/README.md) · [Results](../../RESULTS.md)

OpenAI supplies both exponentials proofs. The third cuboid, sixth powers and factorial primes have partial results.

| ID | Evidence | Submission decision |
|---|---|---|
| [415](415.md) | Cubic reduction on the permitted geometric progression and 318963 exact tests. | Proof outside that locus and full cubic case missing. · [Related PR #1850](https://github.com/google-deepmind/formal-conjectures/pull/1850) |
| [416](416.md) | Sixth powers through right-hand base 3500. | The six-term equality is outside the strict counterexample range. · [Related PR #3133](https://github.com/google-deepmind/formal-conjectures/pull/3133) |
| [417](417.md) | OpenAI four exponentials theorem, independently checked by Sutherland. | Paired citation branch under issue #10691. Human review outstanding. |
| [418](418.md) | OpenAI real-power corollary, also deduced from 417 by multiplicative independence. | Same change as 417. No duplicate submission. |
| [419](419.md) | Wilson reflection and 7391 factor witnesses. | The complements of both sieves still include untested values. · [Related PR #4767](https://github.com/google-deepmind/formal-conjectures/pull/4767) |

[Issue #10691](https://github.com/google-deepmind/formal-conjectures/issues/10691) reports these two statements among fifteen. It is an issue, not a proof link or a PR. The [single proposed reference change](https://github.com/AItoBit/formal-conjectures/commit/4e12f046d4d9d4ba64e28d2819ab1519e12463da) covers both declarations and leaves both categories unchanged. No matching Palomar entry confirmed. A human contributor still needs to review and describe the scope of the paired change under [the contribution rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md). No new PR. Third-party #10394 is about Tarski. The other matching PRs concern the source statements or smaller exponents. The solution already belongs to openai/math. [ID 413 follow-up](../072/413.md) includes the corrected Lean file and three successful axiom checks. Use SymPy 1.14 for the replay. [Header audit](headers.log) for all 15 IDs can be reproduced with [source_check.py](source_check.py) and checkout roots at 91804c04e56b45f7b1a8c398737b9df77a3118d8 and ecc6eb8fff91580c0a16ad135adae1d1323b2c35. This compares text and blob identities only. The [citation build](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50612362616) passed with warnings as errors against the proposed fork commit. It compiles the edited statement file only. It does not rebuild OpenAI’s proof. The paired change requires a human explanation of the distinction between proof, citation and status under the [AI conventions](https://leanprover-community.github.io/contribute/index.html).

[Replay](replay.sh) from this directory with Python 3 and assertions enabled. [Recorded output](../../checks/finite073.log). No new Lean target or axiom audit is claimed. No locally verified complete upstream proof or independent openai/math contribution. Searches include drafts and closed PRs. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
