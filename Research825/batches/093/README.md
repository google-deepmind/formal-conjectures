# Batch 093 · Local IDs 516–520

20 December 2026 · [Prior review](../092/README.md) · [Results](../../RESULTS.md)

Five partial results, including a weighted obstruction for base 17.

| ID | Evidence | Submission decision |
|---|---|---|
| [516](516.md) | A triangular-mean criterion with a quantitative converse. | No uniform asymptotic estimate. · [Related PR #7866](https://github.com/google-deepmind/formal-conjectures/pull/7866) |
| [517](517.md) | Valuations and leading digits for iterated Mersenne terms. | The fifth step remains undecided. · [Related PR #10201](https://github.com/google-deepmind/formal-conjectures/pull/10201) |
| [518](518.md) | A support criterion and two finite exclusion ranges. | Middle factors remain possible. · [Related PR #8251](https://github.com/google-deepmind/formal-conjectures/pull/8251) |
| [519](519.md) | Exact cop number for anchored partial designs. | A restricted graph family. · [Related PR #8307](https://github.com/google-deepmind/formal-conjectures/pull/8307) |
| [520](520.md) | First-prime reduction and a 176-prime covering obstruction. | No decision for all exponents. · [Related PR #8057](https://github.com/google-deepmind/formal-conjectures/pull/8057) |

[520](520.md) includes a checkable rational certificate. Even if every order up to 3000 is allowed, any finite eventual cover needs at least 176 more distinct primes with larger orders. This is a lower bound on a method for excluding all primes. It supplies no prime witness. The dependency audit separates those two claims. The 518 replay uses SymPy. The 520 replay needs no optimizer.

**PR audit.** Searches included drafts in both upstream repositories. AItoBit's [#10201](https://github.com/google-deepmind/formal-conjectures/pull/10201) on Fermat properties was closed unmerged. The valuation argument in 517 goes further but gives no primality proof. Third-party [#9478](https://github.com/google-deepmind/formal-conjectures/pull/9478) concerns the Rotkiewicz implication, while #8251 proves the individual divisor test. [#10784](https://github.com/google-deepmind/formal-conjectures/pull/10784) concerns solved cases and #8307 covers only the weaker growth bound. [#8780](https://github.com/google-deepmind/formal-conjectures/pull/8780) concerns base ten and [#9701](https://github.com/google-deepmind/formal-conjectures/pull/9701) proves finiteness. No new complete result for either upstream, no existing submission needing an update. Prior records retained after the [092 audit](../092/README.md).

[Support.lean](Support.lean) passed [CI 50652033415](https://github.com/AItoBit/Formal-Conjectures-825/actions/runs/50652033415).

```
2026-12-20T16:48:06.7770296Z 'Mersenne.sq_dvd_mersenne_iff_isWieferichPrime' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-20T16:48:06.7771166Z 'Batch093.support_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Exact replay](replay.sh) with Python 3 and assertions enabled produced [identical output twice](../../checks/finite093.log). [Header audit](headers.log) uses [source_check.py](source_check.py) on upstream 91804c04e56b45f7b1a8c398737b9df77a3118d8 and eba4bb653e77d345ced35adab1a25d20ca460701. No external dependency graph was independently rebuilt.

Prepared with OpenAI ChatGPT. No upstream submission or edit. [Register](decisions.csv) retains earlier review dates and evidence hashes unless explicitly revisited. Coverage is selective.
