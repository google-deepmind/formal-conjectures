# Batch 081 · Local IDs 455–459

20 December 2026 · [Prior review](../080/README.md) · [Results](../../RESULTS.md)

Five partial results. Lean verifies that the two universal hyperperfect conjectures are incompatible and that universal existence implies infinitude. Two geometric arguments give sufficient conditions for inscribed squares and rectangles.

| ID | Evidence | Submission decision |
|---|---|---|
| [455](455.md) | A paper argument proves the odd-parameter prediction for at most two distinct prime divisors. | The case of three or more is missing. · [Related PR #8058](https://github.com/google-deepmind/formal-conjectures/pull/8058) |
| [456](456.md) | Witnesses for k through 4 and a support restriction at k=5. | No arbitrary-support exclusion or universal construction. · [Related PR #8058](https://github.com/google-deepmind/formal-conjectures/pull/8058) |
| [457](457.md) | A density-zero upper bound and two conditional routes to infinitude. | A divergent lower bound remains open. · [Related PR #8058](https://github.com/google-deepmind/formal-conjectures/pull/8058) |
| [458](458.md) | Four suitable arcs force an inscribed square of controlled size. | The arcs are extra hypotheses. · [Related PR #8568](https://github.com/google-deepmind/formal-conjectures/pull/8568) |
| [459](459.md) | An orbit deletion bound preserves all positive aspect ratios. | An arbitrary embedding need not retain these orbits. · [Related PR #8568](https://github.com/google-deepmind/formal-conjectures/pull/8568) |

## Scope of verification

[Compatibility.lean](Compatibility.lean) checks four statements against the upstream predicate. For k=5, McCranie's conclusion would require 8 to be prime. Minoli–Bear supplies the witness on which to apply that conclusion. Consequently at least one of the conjectures fails. This does not decide which one. In the other direction, a witness has n>k, so unbounded parameters imply infinitude even without a witness at every k.

The [first run](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50628728202) failed on tactic syntax. The [corrected run](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50629234040) passed against [upstream](https://github.com/google-deepmind/formal-conjectures/tree/ecc6eb8fff91580c0a16ad135adae1d1323b2c35). The audited file matched the workflow input byte for byte after stripping YAML indentation. None of the four results depends on upstream placeholders. The two conjectures appear as explicit hypotheses where needed.

```
2026-12-20T13:12:23.9702472Z 'Batch081.parameter_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T13:12:23.9703314Z 'Batch081.infinitely_many_of_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T13:12:23.9703855Z 'Batch081.infinitely_many_of_minoli_bear' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T13:12:23.9704349Z 'Batch081.incompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Header checks](headers.log) use [source_check.py](source_check.py) with the pinned checkout 91804c04e56b45f7b1a8c398737b9df77a3118d8 and the upstream checkout above. All five agree with the catalog. Both runs of the five main experiments agreed byte for byte with Python 3 and assertions enabled. [ID 456](456.md) describes the separate five-prime search. Paper arguments and Python checks are not Lean proofs.

## Submission review

The linked PRs are third-party contributions. mzhorvath1 introduced the number theory statements. [barislabs #8753](https://github.com/google-deepmind/formal-conjectures/pull/8753) and [#8594](https://github.com/google-deepmind/formal-conjectures/pull/8594) concern the separate k=2 result. yooeonwoo linked restricted and existential geometry results. [smmercuri #5738](https://github.com/google-deepmind/formal-conjectures/pull/5738) discusses smoothness. We checked hyperperfect, InscribedSquare, square peg and inscribed rectangle in both repositories. No matching original solution submission identified.

[AItoBit's compatibility proposal](https://github.com/AItoBit/formal-conjectures/commit/a05a02c58a7874bf0aaf82b9a90b8ba6a2ce6f86) adds only API and test lemmas. Its [module check](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50629673170) is distinct from the successful standalone run. No matching PR by head or issue for this implication was identified. A substantive issue and PR description need human authorship under the [contribution rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib conventions](https://mathlib.org/contribute/index.html). No upstream PR, draft or edit made. [Prior results and decisions](earlier.md). Research and code assisted by OpenAI ChatGPT.

[Replay](replay.sh) from this directory with Python 3 and assertions enabled. [Recorded output](../../checks/finite081.log). See the scope of the checks above. No locally verified complete upstream proof or independent openai/math contribution. Searches include drafts and closed PRs. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
