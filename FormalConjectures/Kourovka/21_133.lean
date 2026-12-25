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
# Problem 21.133

by M. Trombetti

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.133.
-/

@[expose] public section

namespace Kourovka.«21.133»

/--
A group $G$ has a *subnormal abelian series* if there is a finite chain
$\{1\} = H_0 \leqslant H_1 \leqslant \dots \leqslant H_n = G$ such that each $H_i$ is normal in
$H_{i+1}$ and each quotient $H_{i+1} / H_i$ is abelian.
-/
def HasSubnormalAbelianSeries (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (H : ℕ → Subgroup G), H 0 = ⊥ ∧ H n = ⊤ ∧
    ∀ i < n, H i ≤ H (i + 1) ∧
      (∀ x ∈ H (i + 1), ∀ y ∈ H i, x * y * x⁻¹ ∈ H i) ∧
      (∀ x ∈ H (i + 1), ∀ y ∈ H (i + 1), x * y * x⁻¹ * y⁻¹ ∈ H i)

/--
Does a group need to have a subnormal abelian series if every countable subgroup of it has such
a series?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_133 :
    ∀ (G : Type) (_ : Group G),
      (∀ H : Subgroup G, Countable H → HasSubnormalAbelianSeries H) →
        HasSubnormalAbelianSeries G := by
  sorry

/-- Every abelian group has a subnormal abelian series of length one. -/
@[category test, AMS 20]
theorem hasSubnormalAbelianSeries_of_comm {G : Type*} [CommGroup G] :
    HasSubnormalAbelianSeries G := by
  refine ⟨1, fun i => if i = 0 then ⊥ else ⊤, by simp, by simp, ?_⟩
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  refine ⟨bot_le, ?_, ?_⟩
  · intro x _ y hy
    simp only [↓reduceIte, Subgroup.mem_bot] at hy ⊢
    subst hy
    simp
  · intro x _ y _
    simp

/-- The trivial group has a subnormal abelian series. -/
@[category test, AMS 20]
theorem hasSubnormalAbelianSeries_punit : HasSubnormalAbelianSeries PUnit :=
  hasSubnormalAbelianSeries_of_comm

/-- Every cyclic group has a subnormal abelian series. -/
@[category test, AMS 20]
theorem hasSubnormalAbelianSeries_of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    HasSubnormalAbelianSeries G :=
  letI := IsCyclic.commGroup (α := G)
  hasSubnormalAbelianSeries_of_comm

end Kourovka.«21.133»
