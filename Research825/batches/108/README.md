# Batch 108 · Local IDs 591–595

20 December 2026 · [Prior review](../107/README.md) · [Results](../../RESULTS.md)

One external affirmative result and four partial results.

| ID | Evidence | Submission decision |
|---|---|---|
| [591](591.md) | OpenAI and a later saturation proof. Written reconstruction. | Existing third-party reference PR. · [Related PR #10409](https://github.com/google-deepmind/formal-conjectures/pull/10409) |
| [592](592.md) | Distinct-root bound via gate charges. | No general polynomial control. · [Related PR #8204](https://github.com/google-deepmind/formal-conjectures/pull/8204) |
| [593](593.md) | A spectral regime for all finite trees. | Large norms remain. · [Related PR #5725](https://github.com/google-deepmind/formal-conjectures/pull/5725) |
| [594](594.md) | Transfer with a quantitative witness size. | Unrestricted orientation still needed. · [Related PR #5725](https://github.com/google-deepmind/formal-conjectures/pull/5725) |
| [595](595.md) | A divisor split and a seven-increment obstruction. | No bound for all primes. · [Related PR #10474](https://github.com/google-deepmind/formal-conjectures/pull/10474) |

**Scope.** The proof reconstruction of Seymour uses earlier work. The charge argument for integer roots gives no complexity separation. The same orientation is kept in the spectral bound and the transfer, with the full norm range still missing. For 595 we find a least-denominator delay of seven through 10^7. The formal certificate checks the sufficient algebraic split only. The finite computation and the converse use separate arguments. The Python replay for 592 uses SymPy 1.14. ChatGPT agents walk and serre contributed to 591 and 593–594.

**Submission audit.** Both upstreams were searched including drafts and closed PRs. [#10409](https://github.com/google-deepmind/formal-conjectures/pull/10409) by markprizmic1-source already proposes the reference for 591. An independent replay of the external proof was not performed. Third-party #8204 introduced the polynomial statement. Third-party #5725 concerns the spider case. For 595 [#10474](https://github.com/google-deepmind/formal-conjectures/pull/10474) by stokes is merged for the mod-60 reduction, and [#9582](https://github.com/google-deepmind/formal-conjectures/pull/9582) by synsis concerns density zero. None of the new partial results gives a global resolution or an independently reviewed change for OpenAI. A new substantive submission would also need a human-written description under the upstream conventions. Earlier evidence carried forward after hash and PR delta checks.

[Split.lean](Split.lean) passed [CI 50687484461](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50687484461).

```
2026-12-20T22:23:32.5692180Z 'Batch108.split' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite108.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and daa7111b30e488af33b96f5d0b11922a2a83d446. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
