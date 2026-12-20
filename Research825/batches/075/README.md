# Batch 075 · Local IDs 425–429

20 December 2026 · [Prior review](../074/README.md) · [Results](../../RESULTS.md)

Three external answers across two mathematical results. Both Fibonacci targets remain partial.

| ID | Evidence | Submission decision |
|---|---|---|
| [425](425.md) | OpenAI abc and Prizmic’s Fermat–Catalan application. Endpoint reduction at ε = 1/41. | Existing implication PRs and no local build of the unconditional chain. · [Related PR #10794](https://github.com/google-deepmind/formal-conjectures/pull/10794) |
| [426](426.md) | Twelve prime values through index 93 and a restriction on all prime divisors. | Divisor infinitude does not give prime values. · [Related PR #264](https://github.com/google-deepmind/formal-conjectures/pull/264) |
| [427](427.md) | Lean prime-index restriction and automatic Fibonacci congruence at every prime index above five. | The same congruence holds at 282 certified composite examples. · [Related PR #355](https://github.com/google-deepmind/formal-conjectures/pull/355) |
| [428](428.md) | OpenAI subgroup obstruction transferred to arbitrary closed intervals. | One citation proposal covers both. Proof outside the Lean release. · [Related PR #8204](https://github.com/google-deepmind/formal-conjectures/pull/8204) |
| [429](429.md) | OpenAI Theorem 1.2 directly excludes the universal upper-interval claim. | Same paper as 428. No separate submission. · [Related PR #8204](https://github.com/google-deepmind/formal-conjectures/pull/8204) |

[FibIndices.lean](FibIndices.lean) passed [CI run 50617331514](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50617331514) with warnings as errors. Each of divisor_obstruction and prime_index reports only propext, Classical.choice and Quot.sound. These are necessary conditions. No compilation of the external proofs is claimed.

The 425 changes in third-party PRs #10794 and #9921 address consequences of abc. The open conditional work and the unconditional dependency still to be checked are distinguished in the report. The change to the neighboring Darmon–Granville variant between the pinned and live modules does not change 425. Tlringer's #264 and mo271's #355 concern Fibonacci statements. Mzhorvath1's #8204 introduced the lattice targets. Searches for the terms Fermat-Catalan, Fibonacci primes, finite lattice representation, FiniteLatticeRepresentationProblem and finite congruence lattices found no corresponding PR in openai/math.

[Single fork citation proposal](https://github.com/AItoBit/formal-conjectures/commit/2518f67941f8df8296f00dfcd62f53c954489c00) for both 428 and 429. [Issue #1795](https://github.com/google-deepmind/formal-conjectures/issues/1795) concerns the original problem. The proposed edit leaves tags and polarity unchanged. It needs human review and a contributor's explanation of the distinction between the reported informal solution and the narrower formalization under the [contribution rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [AI policy](https://leanprover-community.github.io/contribute/index.html). [Statement build](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50617455143) concerns only the edited module. [Header checks](headers.log) use [source_check.py](source_check.py) with the pinned 91804c04e56b45f7b1a8c398737b9df77a3118d8 and live ecc6eb8fff91580c0a16ad135adae1d1323b2c35 checkout roots in that order. These check statement fidelity only. Research and code assisted by OpenAI ChatGPT.

[Replay](replay.sh) from this directory with Python 3 and assertions enabled. [Recorded output](../../checks/finite075.log). See the scope of the checks above. No locally verified complete upstream proof or independent openai/math contribution. Searches include drafts and closed PRs. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
