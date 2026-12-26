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
# Problem 15.41(a–c)

by M. R. Vaughan-Lee

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.41(a–c).
-/

@[expose] public section

namespace Kourovka.«15.41»

/--
The nilpotency classes of all finite $m$-generated groups of exponent dividing $p$ are bounded
by $b(m)$. Since every such group is a quotient of the restricted Burnside group $R(m, p)$, and
$R(m, p)$ is itself such a group, this is equivalent to bounding the nilpotency class of
$R(m, p)$.
-/
def RestrictedBurnsideClassBound (p : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (G : Type) [Group G] [Finite G],
    (∃ s : Fin m → G, Subgroup.closure (Set.range s) = ⊤) →
      (∀ g : G, g ^ p = 1) → Group.nilpotencyClass G ≤ b m

/--
Let $R(m, p)$ denote the largest finite $m$-generator group of prime exponent $p$. Can the
nilpotency class of $R(m, p)$ be bounded by a polynomial in $m$? This is true for
$p = 2, 3, 5, 7$. The polynomial may depend on $p$.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_41.parts.i :
    ∀ p : ℕ, p.Prime →
      ∃ P : Polynomial ℕ, RestrictedBurnsideClassBound p (fun m => P.eval m) := by
  sorry

/--
Let $R(m, p)$ denote the largest finite $m$-generator group of prime exponent $p$. Can the
nilpotency class of $R(m, p)$ be bounded by a linear function in $m$? This is true for
$p = 2, 3, 5$. The linear function may depend on $p$.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_41.parts.ii :
    ∀ p : ℕ, p.Prime →
      ∃ A B : ℕ, RestrictedBurnsideClassBound p (fun m => A * m + B) := by
  sorry

/--
In particular, can the nilpotency class of $R(m, 7)$ be bounded by a linear function in $m$?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_41.parts.iii :
    ∃ A B : ℕ, RestrictedBurnsideClassBound 7 (fun m => A * m + B) := by
  sorry

/-- A linear bound on the nilpotency classes gives a polynomial bound. -/
@[category test, AMS 20]
theorem exists_polynomial_of_linear {p A B : ℕ}
    (h : RestrictedBurnsideClassBound p (fun m => A * m + B)) :
    ∃ P : Polynomial ℕ, RestrictedBurnsideClassBound p (fun m => P.eval m) := by
  refine ⟨Polynomial.C A * Polynomial.X + Polynomial.C B, ?_⟩
  intro m G _ _ hs hp
  simpa using h m G hs hp

end Kourovka.«15.41»
