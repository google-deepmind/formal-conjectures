# Batch 040 · Local IDs 247–251

16 December 2026 · [Results](../../RESULTS.md) · [Earlier decisions](../039/README.md)

Three partial results, one negative answer and one external affirmative claim. All five source blobs agree with the inventory. Problem 17 has no homogeneity hypothesis, so its counterexample does not settle Problems 15 and 16.

| ID | Evidence and replay | Latest submission review on 16 December |
|---|---|---|
| [247](247.md) | [Local orbit coding](orbit.py) and a [closed-copy lemma](Stone40.md) | [1865](https://github.com/google-deepmind/formal-conjectures/pull/1865) introduced the questions. Unrestricted preimages remain out of reach. |
| [248](248.md) | A countably tight group quotient suffices. [Finite translates](first.py). | No such quotient is known here for a general X. The change in [5746](https://github.com/google-deepmind/formal-conjectures/pull/5746) concerns a different question. |
| [249](249.md) | [Common metric fibers](card.py) under failure of the cardinal bound | No exclusion of large disjoint families. AItoBit's [10267](https://github.com/google-deepmind/formal-conjectures/pull/10267) concerns question statements. |
| [250](250.md) | [Previously recorded refutation by @shakayami](https://github.com/lefttosolve2/open-math-agents/pull/135009), a written subset-tree variant, [formal core](Paths40.md) and [finite replay](mono.py) | [5746](https://github.com/google-deepmind/formal-conjectures/pull/5746) corrected the statement. No verified Palomar entry for a new solution link. |
| [251](251.md) | Li's preprint covers the weak planar target. [Square perturbations](spots.py) test a separate restricted route. | [8650](https://github.com/google-deepmind/formal-conjectures/pull/8650) already cites Li. The OpenAI reference concerns smooth boundaries. No new status change. |

## Publication checkpoint

The documentation changes for [250](https://github.com/AItoBit/formal-conjectures/commit/010570c2b82241d62eaf63acaa919f0f2be0bd1d) and [251](https://github.com/AItoBit/formal-conjectures/commit/8c8117382c4ea9d8fc35b11efc228259b52e7cd2) are on separate AItoBit branches. Only comments changed. These are **bibliographic proposals**, with no upstream PR opened at this check. Await human-authored descriptions under [DeepMind's contribution rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and the [linked AI conventions](https://mathlib.org/contribute/index.html). The upstream module builds remain unchecked. Check the existing branches and any subsequent submissions before proceeding. No matching new contribution to openai/math identified. Earlier dispositions stand pending changes to the underlying evidence.

Run [replay.sh](replay.sh) and compare [the outputs](../../checks/finite040.log). The local project built on Lean 4.16.0. [Nine declarations for 247](../../checks/Stone40.json) and [seven for 250](../../checks/Paths40.json) were checked individually. No full Mathlib replay of the external proof or of the analytic paper is claimed.

Next pending local IDs are 252–256.
