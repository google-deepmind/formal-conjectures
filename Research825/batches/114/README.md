# Batch 114 · Local IDs 621–625

21 December 2026 · [Prior review](../113/README.md) · [Results](../../RESULTS.md)

An external answer to Tarski's question, a threshold equivalence and primitive multiplicity bounds for fifth powers, and obstructions to fixed-prime arguments for Thabit numbers.

| ID | Evidence | Submission decision |
|---|---|---|
| [621](621.md) | Tarski decidability via OpenAI Corollary 1.4 and Macintyre–Wilkie. | Existing third-party citation proposal. Full Lean transfer unverified. · [Related PR #10394](https://github.com/google-deepmind/formal-conjectures/pull/10394) |
| [622](622.md) | Two primitive representations force three split primes. | No collision or general exclusion. · [Related PR #5730](https://github.com/google-deepmind/formal-conjectures/pull/5730) |
| [623](623.md) | Lean equivalence and a separate multiplicity bound by prime supports. | Threshold reduction leaves the central existence question open. · [Related PR #2333](https://github.com/google-deepmind/formal-conjectures/pull/2333) |
| [624](624.md) | Classified K(n) through n=2048 by divisor, Fermat and trace tests. | No proof of infinitely many prime values. · [Related PR #7970](https://github.com/google-deepmind/formal-conjectures/pull/7970) |
| [625](625.md) | Arbitrary factor counts despite finite prime avoidance. | No new simultaneous prime triple or global exclusion. · [Related PR #8248](https://github.com/google-deepmind/formal-conjectures/pull/8248) |

**Scope.** Run sh replay.sh with Python 3.11. ChatGPT agents smallcm and snake9 contributed to 621 and 624–625. The Tarski answer is credited to external work. Lean checks the passage to a minimum and the equivalence only. The support bounds and Lucas trace argument are mathematical arguments with separate computations.

**Submission review.** Searched both upstreams including drafts. For 621 [#10394](https://github.com/google-deepmind/formal-conjectures/pull/10394) by markprizmic1-source already proposes the reference. [#9484](https://github.com/google-deepmind/formal-conjectures/pull/9484) by synsis concerns a different language. Rechecked 578 and AItoBit's merged [#10179](https://github.com/google-deepmind/formal-conjectures/pull/10179), a Hermite–Lindemann consequence. For 622–623 the draft [#4194](https://github.com/google-deepmind/formal-conjectures/pull/4194) is about other problems. The threshold lemma could support a future test after human review and the required issue and build process under the [contribution rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md). It supplies no witness. No defect in the openai/math results was identified.

[Minimum.lean](Minimum.lean) passed [CI 50696611864](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50696611864).

```
2026-12-20T23:51:36.6524365Z 'Batch114.minimum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T23:51:36.6524963Z 'Batch114.lower_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T23:51:36.6526071Z 'Batch114.fifth_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite114.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and d1f24e8a56277eeeba6224a1bca763a4774d2f7a. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
