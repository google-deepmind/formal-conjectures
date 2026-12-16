# Prime pairs on the two reduced classes modulo six

[382](382.md) · [383](383.md) · [384](384.md) · [Lean proof](Pair66.lean) · [Upstream statements](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Wikipedia/Dickson.lean)

## Scope and proof

* **382.** Fix a positive natural k. The endpoints p and p + 2k need only be prime. For p > 3, each endpoint lies in residue 1 or 5 modulo 6. If k is 0 modulo 3, the residues coincide. If k is 1 or 2 modulo 3, the residues are respectively (5,1) or (1,5), and the midpoint is divisible by 3. The theorem `manyGap` proves that unboundedness is equivalent to unboundedness in at least one allowed parametrization. If the class 1 parameters are bounded by K or forbidden, a pair with p > 6(K+N)+6 forces a class 5 parameter greater than N. This handles the disjunction for k divisible by 3 without assuming either class individually infinite. The reduction also holds for k = 0, outside the question.
* **383.** `Safe p` means p is the Sophie Germain prime and 2p+1 is the safe prime. For p > 3 the class 1 would force 3 to divide 2p+1. The theorem `manySafe` reduces the exact infinitude question to simultaneous primality of 6t+5 and 12t+11 for unbounded t. The small pairs (2,5) and (3,7) do not affect infinitude.
* **384.** At k = 2 the admissible forms are 6t+1 and 6t+5. The three intermediate integers have residues 2, 3 and 4, excluding every intermediate prime when p > 3. Thus `manyNext` also proves equivalence to infinitely many consecutive prime gaps of size four. The pair (3,7) has intermediate prime 5 and shows why a pointwise version needs the cutoff. The lemma `disjoint` shows that a simultaneous starting prime for 383 and 384 must equal 3.

## Verification boundary

Run `lean Pair66.lean` with Lean 4.16.0 and Std. All 13 theorem dependency checks reported subsets of `propext`, `Classical.choice`, and `Quot.sound`. The definitions are local. A prime is an integer in the naturals greater than one with no divisor strictly between one and itself, tested by remainder. A set of naturals is infinite exactly when it is unbounded, since each bounded set lies in a finite initial segment and each finite set admits a bound. These bridges to Mathlib's primality and subtype infinitude are mathematical explanations here. The upstream file was not imported. None of the reductions establishes simultaneous primality at arbitrarily large arguments. Residue tests alone fail even for cousin candidates such as (25,29).
