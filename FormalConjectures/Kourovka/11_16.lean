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
# Problem 11.16

by R. Brandl

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.16.
-/

@[expose] public section

namespace Kourovka.«11.16»

/--
The iterated commutator $[x, {}_n y]$, where $[x, {}_0 y] = x$,
$[x, {}_{n+1} y] = [[x, {}_n y], y]$, and $[x, y] = x^{-1} y^{-1} x y$.
-/
def engelCommutator {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => x
  | n + 1 => (engelCommutator x y n)⁻¹ * y⁻¹ * engelCommutator x y n * y

/-- The class $\mathcal{V}_r$ consists of the finite groups $G$ satisfying the law
$[x, {}_r y] = [x, {}_s y]$ for some $s = s(G) > r$. -/
def InBrandlClass (r : ℕ) (G : Type*) [Group G] : Prop :=
  Finite G ∧ ∃ s : ℕ, r < s ∧ ∀ x y : G, engelCommutator x y r = engelCommutator x y s

/-- $G$ has a series $1 = N_0 \le N_1 \le \cdots \le N_k = G$ of normal subgroups of $G$
with nilpotent factors. For a finite soluble group, the least such $k$ is its Fitting length. -/
def HasNilpotentSeries (G : Type*) [Group G] (k : ℕ) : Prop :=
  ∃ N : ℕ → Subgroup G, N 0 = ⊥ ∧ N k = ⊤ ∧
    ∀ i < k, N i ≤ N (i + 1) ∧
      ∃ _ : (N i).Normal,
        Group.IsNilpotent ((N (i + 1)).map (QuotientGroup.mk' (N i)))

/--
(a) Is there a function $f$ such that every soluble group in $\mathcal{V}_r$ has Fitting length
less than $f(r)$?
-/
@[category research open, question, AMS 20]
theorem kourovka_11_16.parts.i :
    ∃ f : ℕ → ℕ, ∀ r : ℕ, 0 < r →
      ∀ (G : Type) [Group G], InBrandlClass r G → Group.IsSolvable G →
        ∃ k : ℕ, k < f r ∧ HasNilpotentSeries G k := by
  sorry

/--
(b) Is it true that $\mathcal{V}_r$ contains only finitely many nonabelian simple groups, up to
isomorphism?
-/
@[category research open, question, AMS 20]
theorem kourovka_11_16.parts.ii :
    ∀ r : ℕ, 0 < r →
      ∃ (m : ℕ) (S : Fin m → FiniteGrp.{0}),
        ∀ (G : Type) [Group G], InBrandlClass r G → IsSimpleGroup G →
          (¬ ∀ x y : G, x * y = y * x) →
          ∃ i : Fin m, Nonempty (G ≃* S i) := by
  sorry

/-- In an abelian group, every iterated commutator of positive length is trivial. -/
@[category test, AMS 20]
theorem engelCommutator_of_commGroup {G : Type*} [CommGroup G] (x y : G) (n : ℕ) :
    engelCommutator x y (n + 1) = 1 := by
  induction n with
  | zero =>
    simp only [engelCommutator]
    calc
      x⁻¹ * y⁻¹ * x * y = x⁻¹ * x * (y⁻¹ * y) := by ac_rfl
      _ = 1 := by simp
  | succ n ih =>
    rw [engelCommutator, ih]
    simp

end Kourovka.«11.16»
