# Submission review · 20 December 2026

Compared all 117 proposed answers in [RESULTS.md](../../RESULTS.md) with the positive and negative entries of the [080 register](../080/decisions.csv). The ID sets agree. There are 24 proposed answers with evidence outside the numbered batch folders, including the pre-001 work. All 493 evidence digests match the files from work archive version 63. This checks continuity and submission eligibility where changes are known. It does not rerun each proof.

The [Formal Conjectures search](https://github.com/google-deepmind/formal-conjectures/pulls?q=is%3Apr+updated%3A%3E%3D2026-12-20T12%3A50%3A00Z) and [openai/math search](https://github.com/openai/math/pulls?q=is%3Apr+updated%3A%3E%3D2026-12-20T12%3A50%3A00Z) for changes since 12:50 UTC returned no results at first inspection. Search includes drafts and closed PRs. Search lag, different terms or changes after lookup are possible. The following separately fetched proposals were open and outside draft at inspection, except where a fork has no matching PR.

| IDs | Assessment |
|---|---|
| 352 | AItoBit [#10956](https://github.com/google-deepmind/formal-conjectures/pull/10956) concerns documentation only. |
| 406 | AItoBit [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) cites Desai's Corollary 1.3. Bibliography only. No status change or independent proof. |
| 425 | [ahrazzle #10794](https://github.com/google-deepmind/formal-conjectures/pull/10794) and [StevenHrovat #9921](https://github.com/google-deepmind/formal-conjectures/pull/9921) cover conditional implications. No independent unconditional build here. |
| 428–429 | No PR from AItoBit's research-825-cite-lattice-428-429 head. The [citation proposal](../077/earlier.md) still requires human review of scope and author text. |
| 431 | No PR from research-825-cookson-431. [synsis #9444](https://github.com/google-deepmind/formal-conjectures/pull/9444) concerns Flint. The Cookson proposal requires a distinct issue and a human description. |
| 446 | [RaphaelSteiner21 #10695](https://github.com/google-deepmind/formal-conjectures/pull/10695) already proposes the external solution reference. |
| 453–454 | No PR from research-825-hasse-weil-orders-080. The [API lemmas](../080/README.md) require human discussion. AItoBit [#6587](https://github.com/google-deepmind/formal-conjectures/pull/6587) is a conditional BSD comparison. |
| 707 | AItoBit [#10951](https://github.com/google-deepmind/formal-conjectures/pull/10951) is a bound. [shubhamphal #9022](https://github.com/google-deepmind/formal-conjectures/pull/9022) covers the disproof. |

No new PR, draft, update or registry submission. Prior decisions without a material change carry forward. [Contribution rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) adopt [Mathlib conventions](https://mathlib.org/contribute/index.html) on human-authored substantive issue and PR descriptions.

A later refresh returned [Icarus-K-Laplace #10943](https://github.com/google-deepmind/formal-conjectures/pull/10943) for Erdős problem 617, whose module is outside this inventory. The openai/math delta was still empty.
