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

public import FormalConjecturesForMathlib.GroupTheory.Words

@[expose] public section

/-!
# Marginal subgroups

The marginal subgroup of a word consists of the group elements that can multiply any single
argument of the word, on either side, without changing its value.
-/

namespace Group

/-- The marginal subgroup $v^*(G)$ of a word $v$: the elements $g$ such that multiplying any single
argument of $v$ on the left or on the right by $g$ never changes the value of $v$. -/
def marginalSubgroup (G : Type*) [Group G] {α : Type*} [DecidableEq α] (v : FreeGroup α) :
    Subgroup G where
  carrier := {g : G | ∀ (x : α → G) (i : α),
    FreeGroup.lift (Function.update x i (g * x i)) v = FreeGroup.lift x v ∧
    FreeGroup.lift (Function.update x i (x i * g)) v = FreeGroup.lift x v}
  one_mem' := by
    intro x i
    simp
  mul_mem' := by
    intro g h hg hh x i
    constructor
    · have h₁ := (hh x i).1
      have h₂ := (hg (Function.update x i (h * x i)) i).1
      simpa [Function.update_self, Function.update_idem, mul_assoc] using h₂.trans h₁
    · have h₁ := (hg x i).2
      have h₂ := (hh (Function.update x i (x i * g)) i).2
      simpa [Function.update_self, Function.update_idem, mul_assoc] using h₂.trans h₁
  inv_mem' := by
    intro g hg x i
    constructor
    · have h := (hg (Function.update x i (g⁻¹ * x i)) i).1
      have he : Function.update (Function.update x i (g⁻¹ * x i)) i
          (g * Function.update x i (g⁻¹ * x i) i) = x := by
        simp
      rw [he] at h
      exact h.symm
    · have h := (hg (Function.update x i (x i * g⁻¹)) i).2
      have he : Function.update (Function.update x i (x i * g⁻¹)) i
          (Function.update x i (x i * g⁻¹) i * g) = x := by
        simp [mul_assoc]
      rw [he] at h
      exact h.symm

@[simp]
theorem mem_marginalSubgroup {G : Type*} [Group G] {α : Type*} [DecidableEq α]
    {v : FreeGroup α} {g : G} :
    g ∈ marginalSubgroup G v ↔ ∀ (x : α → G) (i : α),
      FreeGroup.lift (Function.update x i (g * x i)) v = FreeGroup.lift x v ∧
      FreeGroup.lift (Function.update x i (x i * g)) v = FreeGroup.lift x v :=
  Iff.rfl

/-- Mapping a word on finitely many variables into `FreeGroup ℕ` does not change the verbal
subgroup it generates. -/
theorem verbalSubgroup_singleton_map_fin (G : Type*) [Group G] {k : ℕ}
    (v : FreeGroup (Fin k)) :
    verbalSubgroup {FreeGroup.map (Fin.val : Fin k → ℕ) v} G =
      Subgroup.closure (Set.range fun f : FreeGroup (Fin k) →* G => f v) := by
  apply congrArg Subgroup.closure
  ext g
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨FreeGroup.lift (fun i : Fin k => f i.val), ?_⟩
    have hf : (FreeGroup.lift f).comp (FreeGroup.map (Fin.val : Fin k → ℕ)) =
        FreeGroup.lift (fun i : Fin k => f i.val) := by
      apply FreeGroup.ext_hom
      intro i
      simp
    exact (DFunLike.congr_fun hf v).symm
  · rintro ⟨f, rfl⟩
    let e : ℕ → G := fun n => if h : n < k then f (FreeGroup.of ⟨n, h⟩) else 1
    refine ⟨e, ?_⟩
    symm
    have hf : (FreeGroup.lift e).comp (FreeGroup.map (Fin.val : Fin k → ℕ)) = f := by
      apply FreeGroup.ext_hom
      intro i
      simp [e, i.isLt]
    exact (DFunLike.congr_fun hf v).symm

end Group
