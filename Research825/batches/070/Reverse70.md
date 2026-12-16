# ID 404 · Decimal reversal modulo 198

[Catalog entry](../../catalog/Wikipedia/404.md) · [Lean proof](Reverse70.lean) · [Pinned definitions](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Wikipedia/Emirp.lean)

Write p for a prime of at least two digits and r for its distinct prime decimal reversal. For the canonical decimal expansion, the final digit must belong to {1,3,7,9}, by excluding divisors 2 and 5. Thus the reversal has full length. Applying the same argument to r restricts the leading digit of p as well. A one-digit number cannot give a distinct reversal.

For any list of digits, the place weights modulo 99 alternate between 1 and 10 because 100 ≡ 1. Reversing odd-length lists preserves the weights modulo 99. For even length the weights switch, equivalent to multiplying by 10. Since p and r are odd, the multiplier can be lifted to its odd representative modulo 198. The theorem `sharpen` gives

* odd length, r ≡ p (mod 198)
* even length, r ≡ 109p (mod 198).

In particular, every such gap is divisible by 18. For odd lengths the stronger divisor 198 is sharp as a universal gap divisor since 113 and 311 are primes differing by 198. For even lengths the primes 13 and 31 differ by 18. The constraints alone leave composite reversals, for instance 19 and 91 = 7 × 13.

## Verification boundary

The Lean file uses a least-significant-first decimal list, with value given by the recursion d + 10 times the remaining value. The congruence modulo 99 needs no digit bounds. The endpoint lemma assumes the last digit is less than ten and the leading digit is positive. Prime means greater than one with no nontrivial proper divisor. The final congruence takes the two lower bounds of ten explicitly. Connecting these definitions to Mathlib's canonical digit list and prime predicate remains a paper-level step. The numerical examples above are explanatory. Producing pairs at unbounded lengths remains open.

Lean 4.16.0 with Std compiled all seven theorems. All axiom checks returned subsets of `propext`, `Classical.choice`, and `Quot.sound`. The upstream module was not compiled.
