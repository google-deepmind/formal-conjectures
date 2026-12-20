# Batch 110 · Local IDs 601–605

21 December 2026 · [Prior review](../109/README.md) · [Results](../../RESULTS.md)

One external negative manuscript and four partial results.

| ID | Evidence | Submission decision |
|---|---|---|
| [601](601.md) | No crossover through 10¹⁹ + 5 billion under published inputs. | The log cutoff remains far beyond this. · [Related PR #8357](https://github.com/google-deepmind/formal-conjectures/pull/8357) |
| [602](602.md) | OpenAI dimension-three counterexample at manuscript level. | Duplicate references and unverified geometry. · [Related PR #9438](https://github.com/google-deepmind/formal-conjectures/pull/9438) |
| [603](603.md) | 247 pairs and a square-root lower count of digit candidates surviving any fixed finite sieve. | No infinite simultaneous prime supply. · [Related PR #8779](https://github.com/google-deepmind/formal-conjectures/pull/8779) |
| [604](604.md) | Exactly two optimal completions of a fixed 125-edge core. | Global optimum unknown. · [Related PR #8757](https://github.com/google-deepmind/formal-conjectures/pull/8757) |
| [605](605.md) | An exponent-independent exclusion through prime 5000. | No unrestricted upper cap. · [Related PR #4030](https://github.com/google-deepmind/formal-conjectures/pull/4030) |

**Scope.** The 601 block estimate extends the local calculation by one billion integers using the published inputs in 600. Only the combination of inequalities was mechanized. The 602 counterexample is an external manuscript claim. Its conditional refinement and the restricted 604 optimum were prepared with ChatGPT agents smallcm and snake9. The 605 dependency audit leaves unrestricted support open. Run sh replay.sh with Python 3.11 and SymPy 1.14.

**Submission review.** Searched both upstreams including drafts. For 602 there are two open bibliographic proposals, [#7214](https://github.com/google-deepmind/formal-conjectures/pull/7214) and [#9438](https://github.com/google-deepmind/formal-conjectures/pull/9438), both by others. For 604 the 191-edge lower bound merits a separate human review before a substantive bounds update under the [contribution rules](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [AI conventions](https://mathlib.org/contribute/index.html). No checked replacement for the global answer or correction to openai/math.

**Earlier work.** Verified 637 prior evidence hashes and the proposed-answer list. Rechecked AItoBit's open non-draft bibliographic [#10923](https://github.com/google-deepmind/formal-conjectures/pull/10923) for 406 and [#10984](https://github.com/google-deepmind/formal-conjectures/pull/10984) for 584. The new third-party [#10990](https://github.com/google-deepmind/formal-conjectures/pull/10990) concerns Glynn's special case, leaving 572–573 unresolved. Earlier entries including pre-batch work retain the same decisions. For 006 [#9398](https://github.com/google-deepmind/formal-conjectures/pull/9398) remains an open third-party reference. For 209 AItoBit's [#10579](https://github.com/google-deepmind/formal-conjectures/pull/10579) merged as a reference. For 707 AItoBit's [#10951](https://github.com/google-deepmind/formal-conjectures/pull/10951) is an open bound. For 775 [#10492](https://github.com/google-deepmind/formal-conjectures/pull/10492) is an existing third-party solution proposal. No blanket replay of past proofs.

[The initial CI run](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50692571444) failed on a missing module docstring. Added it and reran the check.

[Blocks.lean](Blocks.lean) passed [CI 50693183989](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50693183989).

```
2026-12-20T23:18:51.3378089Z 'Batch110.block' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite110.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and f631cfca0a560cfd22d4805c7eae26338ece7f56. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
