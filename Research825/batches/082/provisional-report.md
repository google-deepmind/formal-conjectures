# Batch 082 in progress · 20 December 2026

[Last completed batch](../081/README.md) · [Stable inventory](../../index.csv) · [Provisional register](provisional.csv)

The saved five-ID queue remains 460–464. ID 460 was not studied and has no mathematical status change. The four independent records below are provisional. No full batch advancement or total-count changes. Reconcile this directory and the in-progress record before further work. Do not repeat the four reviews without checking for changed evidence.

| ID | Evidence and scope | Submission assessment |
|---|---|---|
| 460 | Pending, no research performed | No result to submit. |
| [461](461.md) | External negative answer on the Hilbert space of sequences. Separate argument for the catalog transfer. | [miraleung #9344](https://github.com/google-deepmind/formal-conjectures/pull/9344) is open and non-draft, proposing a formal disproof link. No duplicate. [barislabs #10252](https://github.com/google-deepmind/formal-conjectures/pull/10252) concerns ℓ¹. |
| [462](462.md) | Partial construction of direct and regular wreath products with the alternating group on five letters. | No general realization. [#8735](https://github.com/google-deepmind/formal-conjectures/pull/8735) and [#6830](https://github.com/google-deepmind/formal-conjectures/pull/6830) already cover other variants. |
| [463](463.md) | OpenAI's released Lean source contains the exact positive conclusion. | [GurdjieffTrader's issue #10691](https://github.com/google-deepmind/formal-conjectures/issues/10691) identifies this theorem. No independent proof claim. |
| [464](464.md) | External affirmative consequence of 463. The finite rational exclusion is independent. | Same source and rationale as 463. No separate PR. |

## Checks

The [source check](source_check.py) compared pinned revision 91804c04e56b45f7b1a8c398737b9df77a3118d8 against ecc6eb8fff91580c0a16ad135adae1d1323b2c35 and the four local statements. See [headers](headers.log). Run `sh replay.sh` with Python 3 and assertions enabled for the four exact experiments. Two executions agreed byte for byte with [the log](checks.log). None is a full external proof replay.

## Prior work and PR checks

[Review through 080](../081/earlier.md). The [081 module integration](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50629673170) subsequently passed. Its four declarations in namespace HyperperfectNumber depend only on propext, Classical.choice and Quot.sound. See the [five-prime follow-up](../081/addendum/README.md) for 456.

Searched both upstream repositories across states including drafts by file, problem and theorem names. Additional Formal Conjectures queries covered Schanuel, OpenAI, EulerPi and issue 10691. [#3380](https://github.com/google-deepmind/formal-conjectures/pull/3380) closed unmerged and does not establish 463 or 464. [#10394](https://github.com/google-deepmind/formal-conjectures/pull/10394) concerns Tarski. No relevant independent correction to openai/math was identified. Public search alone cannot exclude a pending registry entry.

The [AItoBit fork proposal](https://github.com/AItoBit/formal-conjectures/commit/b3f58a9ef5afad6b8ca95b346a6de8f9ade4615c) changes two status tags and cites OpenAI together with the short polynomial argument. This is a proposed status and reference change only. It adds no formal_proof attribute or new placeholder. It is not a PR. The external proof graphs have not been independently replayed. A substantive assessment and human-authored PR description are outstanding under [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) and [Mathlib](https://mathlib.org/contribute/index.html) conventions. Check for pending Palomar entries before submission. No new PR, draft, update or personal registration. Research and code assisted by OpenAI ChatGPT.

## Lean checks

[Independence.lean](Independence.lean) passed [upstream-module CI](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50630092195) and [the proposed module build and audit](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50630308190). Evaluation at the independent pair would identify X₀+X₁ with the constant q if the sum were rational. The evaluations at (0,0) and (1,1) refute this polynomial identity. Algebraic independence is an explicit hypothesis. This verifies 463 ⇒ 464 without assuming a placeholder or rebuilding OpenAI's input. Both workflow inputs matched the recorded file after removing YAML indentation.

```
2026-12-20T13:21:57.8733398Z 'Batch082.irrational_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T13:21:57.8734237Z 'Batch082.irrational_e_plus_pi_of_independence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The refresh for updates since 13:14 UTC showed [#10943](https://github.com/google-deepmind/formal-conjectures/pull/10943) outside the inventory and [shaivsaga #10961](https://github.com/google-deepmind/formal-conjectures/pull/10961) for a variant associated with ID 804. This is a lead only. No math review or status change of 804. The corresponding openai/math delta was empty.

[Invariant.lean](Invariant.lean) passed [CI](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50630384120) against the inspected upstream revision. The source matched the workflow input. This checks equivalence between a pointwise obstruction and nonexistence of a catalog structure at a fixed operator, and transport of an existential obstruction to negation of the universal conclusion on that space. It does not construct the operator, instantiate ℓ² or import the external solution.

```
2026-12-20T13:24:30.5801967Z 'Batch082.obstruction_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T13:24:30.5809561Z 'Batch082.transport' depends on axioms: [propext, Classical.choice, Quot.sound]
```
