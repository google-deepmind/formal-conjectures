# 068 · Integer moment certificates for a union

[Target](../../catalog/GreensOpenProblems/068.md) · [Investigation](068.md) · [Lean source](Incidence.lean)

For each integer x from 1 to N, count how many primes in the half-open interval of the target hit x. Keep these multiplicities in a list R, including zeros. Put I = sum R and U = number of positive entries. Then U equals the union size. Write P for the sum of r(r−1) over entries r. This counts ordered pairs of distinct hitting primes with their common point. These statements also work after deleting entries, with U now a lower bound for the original union.

## What Lean checks

* `decompose`, `cross`, `row`, `cauchy` and `union_bound` give I² ≤ U(I+P) by expanding the second moment and bounding the cross terms at each step of list induction.
* `linear` proves that N ≤ qI, I ≤ N and P ≤ CN imply N ≤ q²(C+1)U, for all natural N,q,C. There is no division by a quantity that might vanish.
* `tangent` and `discrete` give 2tI ≤ P + t(t+1)U for every natural t. The summand slack at a positive r is (r−t)(r−t−1) over the integers. Thus a list supported on the two positive multiplicities t and t+1 gives equality for t ≥ 1. This can sharpen the real moment bound. For R = [1,2], the discrete bound gives 2 and the real bound gives 9/5.

All eight declarations compile with Lean 4.16.0 and each `#print axioms` lists only `propext` and `Quot.sound`. Run `lake env lean batches/013/Incidence.lean` from the root after selecting that toolchain. The conversion from the upstream finite sets and the asymptotic statements below have not been formalized.

## Why some trimming is essential

For the full list I/N tends uniformly to log(52/51) by summing N/p with an error at most one per prime and using the prime harmonic sum asymptotic. Thus I ≤ N eventually. But a uniform P = O(N) is impossible. Assign 1 to every prime, so at x = 1 there are M hits, with M of order N^0.52/log N. The contribution M(M−1) alone is superlinear. This example still yields a linear union since the product of two distinct primes exceeds N and every pair already meets at 1.

A precise written alternative is to discard entries above a fixed threshold H. The linear conjecture is equivalent to the existence of positive integers H,q such that, uniformly for large N, the retained sum is at least N/q. Indeed on the retained list P ≤ (H−1)I, so the Lean criterion suffices. Conversely if U ≥ cN, choose H > 2/c. At most N/H entries exceed H since I ≤ N. At least cN/2 positive entries remain, hence their sum is at least that large. This identifies an open uniform tail question. The moment inequalities do not bound that tail.
