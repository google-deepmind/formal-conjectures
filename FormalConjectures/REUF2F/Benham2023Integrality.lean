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
# Integrality and Thurston Rigidity for Bicritical PCF Polynomials

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Heidi Benham, Alexander Galarraga, Benjamin Hutz, Joey Lupo, Wayne Peng,
and Adam Towsley.
Origin: [Summer@ICERM 2019](https://icerm.brown.edu/program/summer@icerm/si-19).
Reference: H. Benham, A. Galarraga, B. Hutz, J. Lupo, W. Peng, and A. Towsley, *Integrality and
Thurston rigidity for bicritical PCF polynomials*, arXiv:2212.02558.
-/

@[expose] public section

namespace REUF2F.Benham2023Integrality
/-- An index divisor free prime for `(d, k)` (Definition 8). Here `e` is the exact positive
valuation of `d - r`; since `0` divides no positive `e`, the factor `r = 0` needs no special
case. -/
def IsIndexDivisorFreePrime (d k p : ℕ) : Prop :=
  Nat.Prime p ∧ k < p ∧
    ∃ r e : ℕ,
      r ≤ k ∧ 0 < e ∧ p ^ e ∣ d - r ∧ ¬p ^ (e + 1) ∣ d - r ∧ ¬r ∣ e

/-- **Conjecture 3**. Except for `(27, 3)`, every admissible pair `(d, k)` has a prime `p > k`
dividing one factor `d - r` of `d (d - 1) ⋯ (d - k)` such that `r` does not divide the exact
exponent of `p` in that factor. -/
@[category research open, AMS 11 37]
theorem conjecture_goodprime (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ (d - 1) / 2)
    (hne : ((d, k) : ℕ × ℕ) ≠ (27, 3)) :
    ∃ p : ℕ, IsIndexDivisorFreePrime d k p := by
  sorry

end REUF2F.Benham2023Integrality
