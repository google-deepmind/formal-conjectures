# Batch 107 · Local IDs 586–590

20 December 2026 · [Prior review](../106/README.md) · [Results](../../RESULTS.md)

Two external affirmative answers at manuscript level and three partial results.

| ID | Evidence | Submission decision |
|---|---|---|
| [586](586.md) | Joint endpoint reduction and a conditional interval. | Mixed statistic missing. · [Related PR #4014](https://github.com/google-deepmind/formal-conjectures/pull/4014) |
| [587](587.md) | Incompatible prime divisor pairs and a lifting condition. | General composites unresolved. · [Related PR #2464](https://github.com/google-deepmind/formal-conjectures/pull/2464) |
| [588](588.md) | At least eight distinct prime divisors at index twelve. | No later decrease. · [Related PR #3021](https://github.com/google-deepmind/formal-conjectures/pull/3021) |
| [589](589.md) | OpenAI positivity theorem and a quantitative filtration reduction. | Existing third-party bibliographic PR. · [Related PR #7215](https://github.com/google-deepmind/formal-conjectures/pull/7215) |
| [590](590.md) | OpenAI and Linquan Ma on prime quotients. Ramified tangency checks. | Shared source and human assessment pending. · [Related PR #7215](https://github.com/google-deepmind/formal-conjectures/pull/7215) |

**Scope.** The two multiplicity questions share an external proof. They count as two catalog entries. We also give the prime-filtration transfer, including a lower bound, and test two families independently. The walk calculation leaves a mixed endpoint statistic. The Fermat calculation distinguishes a bound on distinct factors from a count with multiplicity. Seven.lean proves the lower bound seven and the conditional implication. The stronger bound eight uses the separate Python check. No later decrease has been established. ChatGPT agents walk and serre contributed reports for 586 and 589–590. The dependency review for 588 left the later upper bound open.

**Submission decisions and retrospective.** Searches included closed and draft PRs in both upstreams. [#10647](https://github.com/google-deepmind/formal-conjectures/pull/10647) concerns small counts. [#8059](https://github.com/google-deepmind/formal-conjectures/pull/8059) concerns a different primality condition. [#8920](https://github.com/google-deepmind/formal-conjectures/pull/8920) already addresses spelling in Selfridge. The prior sufficient condition in #3021 does not prove a decrease. [#7215](https://github.com/google-deepmind/formal-conjectures/pull/7215) is a third-party reference change covering the same positivity result. Updating the status would require substantive human assessment and a human-written description under the [contribution rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib conventions](https://mathlib.org/contribute/index.html). No independent correction to OpenAI's manuscript established.

Checked the preceding 622 evidence hashes and membership of 143 proposal rows. The PR delta since 21:34 UTC did not change the pre-001 partial results or the assessment for Green 9. Third-party [#9398](https://github.com/google-deepmind/formal-conjectures/pull/9398) remains open for 006. AItoBit's bibliographic PRs [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) for 406 and [#10984](https://github.com/google-deepmind/formal-conjectures/pull/10984) for 584 were both open and non-draft. No new proof claimed for an earlier entry.

**Other pre-001 work.** For 021 [#9545](https://github.com/google-deepmind/formal-conjectures/pull/9545) concerns Ruzsa's lower bound, which does not evaluate the exact extremum. AItoBit's [#10579](https://github.com/google-deepmind/formal-conjectures/pull/10579) on 209 was merged as a reference change. [#10951](https://github.com/google-deepmind/formal-conjectures/pull/10951) is AItoBit's open counting bound for 707. Third-party [#9022](https://github.com/google-deepmind/formal-conjectures/pull/9022) and [#10492](https://github.com/google-deepmind/formal-conjectures/pull/10492) are open solution proposals for 707 and 775 respectively. No duplicate or personal Palomar submission.

[Seven.lean](Seven.lean) passed [CI 50686677312](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50686677312).

```
2026-12-20T22:15:52.2628201Z 'Batch107.seven' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T22:15:52.2628902Z 'Batch107.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite107.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and daa7111b30e488af33b96f5d0b11922a2a83d446. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
