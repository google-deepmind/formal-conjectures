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
# Problem 10.42

by G. A. Noskov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 10.42.
-/

@[expose] public section

namespace Kourovka.«10.42»

/-- A group is a *poly-$\mathbb{Z}$-group* if it has a finite series
$1 = G_0 \le G_1 \le \cdots \le G_l = G$ in which each $G_i$ is normal in $G_{i+1}$ and
$G_{i+1}/G_i$ is infinite cyclic. -/
def IsPolyZ (G : Type*) [Group G] : Prop :=
  ∃ (l : ℕ) (H : ℕ → Subgroup G), H 0 = ⊥ ∧ H l = ⊤ ∧
    ∀ i < l, H i ≤ H (i + 1) ∧
      ∃ _ : ((H i).subgroupOf (H (i + 1))).Normal,
        Nonempty ((H (i + 1) ⧸ (H i).subgroupOf (H (i + 1))) ≃* Multiplicative ℤ)

/--
(J. T. Stafford). Let $G$ be a poly-$\mathbb{Z}$-group and let $k$ be a field. Is every finitely
generated projective left $kG$-module either free or isomorphic to a left ideal of $kG$?
-/
@[category research open, question, AMS 16 20]
theorem kourovka_10_42 :
    ∀ (G : Type) [Group G], IsPolyZ G →
      ∀ (k : Type) [Field k] (M : Type) [AddCommGroup M] [Module (MonoidAlgebra k G) M],
        Module.Finite (MonoidAlgebra k G) M → Module.Projective (MonoidAlgebra k G) M →
          Module.Free (MonoidAlgebra k G) M ∨
            ∃ I : Ideal (MonoidAlgebra k G), Nonempty (M ≃ₗ[MonoidAlgebra k G] I) := by
  sorry

/-- The infinite cyclic group is a poly-$\mathbb{Z}$-group. -/
@[category test, AMS 20]
theorem isPolyZ_int : IsPolyZ (Multiplicative ℤ) := by
  refine ⟨1, fun i => if i = 0 then ⊥ else ⊤, by simp, by simp, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  simp only [↓reduceIte, Nat.zero_add, one_ne_zero]
  refine ⟨bot_le, ?_⟩
  have hn : ((⊥ : Subgroup (Multiplicative ℤ)).subgroupOf ⊤).Normal := by
    rw [Subgroup.bot_subgroupOf]
    infer_instance
  refine ⟨hn, ⟨?_⟩⟩
  have e : ((⊥ : Subgroup (Multiplicative ℤ)).subgroupOf ⊤) = ⊥ := Subgroup.bot_subgroupOf _
  exact (QuotientGroup.quotientMulEquivOfEq e).trans
    (QuotientGroup.quotientBot.trans Subgroup.topEquiv)

end Kourovka.«10.42»
