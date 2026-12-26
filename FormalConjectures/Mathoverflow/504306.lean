/-
Copyright 2026 The Formal Conjectures Authors.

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
# Mathoverflow 504306: Repulsion of integer points on elliptic curves

Consider elliptic curves $E_{A,B} : y^2 = x^3 + A x + B$ with $A, B \in \mathbb{Z}$, where
$p^4 \mid A$ implies $p^6 \nmid B$ for every prime $p$. Let $E(\mathbb{Z})$ be the set of
integer solutions $(x, y)$.

Is there a constant $k$ and a function $f(A, B)$, tending to infinity as
$\max\{|A|, |B|\} \to \infty$, such that for every such curve $E(\mathbb{Z})$ can be
partitioned into $k$ subsets on each of which any two distinct points have $x$-coordinates
differing by at least $f(A, B)$?

*References:*
- [mathoverflow/504306](https://mathoverflow.net/questions/504306).
- Asked by [*Stanley Yao Xiao*](https://mathoverflow.net/users/10898/stanley-yao-xiao).
- H. A. Helfgott and A. Venkatesh, *Integral points on elliptic curves and 3-torsion in
  class groups*, arXiv:math/0405560.
-/

@[expose] public section

namespace Mathoverflow504306

/-- The coefficients $A, B$ define a nonsingular short Weierstrass curve and satisfy the
minimality condition of the source. -/
def IsMinimalCurve (A B : ℤ) : Prop :=
  4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
    ∀ p : ℕ, p.Prime → ((p : ℤ) ^ 4 ∣ A → ¬ (p : ℤ) ^ 6 ∣ B)

/-- The integer points on $y^2 = x^3 + A x + B$. -/
def integerPoints (A B : ℤ) : Set (ℤ × ℤ) :=
  {P | P.2 ^ 2 = P.1 ^ 3 + A * P.1 + B}

/-- Can the integer points of every such elliptic curve be partitioned into a uniformly bounded
number of subsets, within each of which distinct points have $x$-coordinates separated by a
quantity tending to infinity with $\max\{|A|, |B|\}$? Empty parts are allowed. -/
@[category research open, question, AMS 11 14]
theorem mathoverflow_504306 :
    ∃ (k : ℕ) (f : ℤ → ℤ → ℝ),
      (∀ M : ℝ, ∃ N : ℕ, ∀ A B : ℤ, IsMinimalCurve A B →
        N ≤ max A.natAbs B.natAbs → M ≤ f A B) ∧
      ∀ A B : ℤ, IsMinimalCurve A B →
        ∃ E : Fin k → Set (ℤ × ℤ),
          (⋃ j, E j) = integerPoints A B ∧
          Pairwise (fun i j => Disjoint (E i) (E j)) ∧
          ∀ j, ∀ P ∈ E j, ∀ Q ∈ E j, P ≠ Q →
            f A B ≤ |((P.1 - Q.1 : ℤ) : ℝ)| := by
  sorry

end Mathoverflow504306
