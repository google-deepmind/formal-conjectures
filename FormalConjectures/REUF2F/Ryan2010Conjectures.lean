/-
Copyright 2027 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Some conjectures on the maximal height of divisors of x^n - 1

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Nathan C. Ryan, Bryan C. Ward, and Ryan Ward.
Origin: [Bucknell Undergraduate Research Group
2008-2009](https://www.eg.bucknell.edu/~theburg/projects/2008.html).
Reference: N. C. Ryan, B. C. Ward, and R. Ward, *Some conjectures on the maximal height of
divisors of x^n - 1*, Involve **3** (2010), no. 4, 451-457.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Ryan2010Conjectures
/-- The height of an integral polynomial: its largest absolute coefficient (Section 1). -/
def height (f : Polynomial ℤ) : ℕ :=
  f.support.sup fun k ↦ (f.coeff k).natAbs

/-- The maximal height over integral polynomial divisors of `X ^ n - 1` (Section 1). -/
def maximalDivisorHeight (n : ℕ) : ℕ :=
  sSup {h | ∃ f : Polynomial ℤ, f ∣ Polynomial.X ^ n - 1 ∧ h = height f}

/-- **Conjecture 4.1** (preprint Conjecture 3.3). For every two distinct primes, the maximal
divisor height at their squared product is attained by one of the two specified cyclotomic
products. -/
@[category research open, AMS 11 12]
theorem conjecture_4_1 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    maximalDivisorHeight (p ^ 2 * q ^ 2) =
      max (height (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic q ℤ *
        Polynomial.cyclotomic (p ^ 2 * q) ℤ * Polynomial.cyclotomic (p * q ^ 2) ℤ))
        (height (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic q ℤ *
          Polynomial.cyclotomic (p ^ 2) ℤ * Polynomial.cyclotomic (q ^ 2) ℤ)) := by
  sorry

end REUF2F.Ryan2010Conjectures
