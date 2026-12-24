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
# Problem 16.21

by L. Vaserstein

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.21.
-/

@[expose] public section

namespace Kourovka.«16.21»

open Matrix

/--
Two matrices in $SL_n(F)$ are similar if they are conjugate in $GL_n(F)$, that is, if there is
$g \in GL_n(F)$ with $g \alpha = \beta g$.
-/
def Similar {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F]
    (α β : SpecialLinearGroup n F) : Prop :=
  ∃ g : GeneralLinearGroup n F,
    (g : Matrix n n F) * (α : Matrix n n F) = (β : Matrix n n F) * (g : Matrix n n F)

/--
Given a non-central matrix $\alpha \in SL_n(F)$ over a field $F$ for $n > 2$, is it true that
every non-central matrix in $SL_n(F)$ is a product of $n$ matrices, each similar to $\alpha$?
-/
@[category research open, question, AMS 20]
theorem kourovka_16_21 :
    ∀ (F : Type) (_ : Field F) (n : ℕ) (_ : 2 < n) (α : SpecialLinearGroup (Fin n) F),
      α ∉ Subgroup.center (SpecialLinearGroup (Fin n) F) →
        ∀ β : SpecialLinearGroup (Fin n) F,
          β ∉ Subgroup.center (SpecialLinearGroup (Fin n) F) →
            ∃ l : List (SpecialLinearGroup (Fin n) F),
              l.length = n ∧ (∀ γ ∈ l, Similar γ α) ∧ l.prod = β := by
  sorry

/-- Every matrix is similar to itself. -/
@[category test, AMS 20]
theorem similar_refl {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F]
    (α : SpecialLinearGroup n F) : Similar α α :=
  ⟨1, by simp⟩

/-- Similarity is symmetric. -/
@[category test, AMS 20]
theorem similar_symm {n : Type} [Fintype n] [DecidableEq n] {F : Type} [Field F]
    {α β : SpecialLinearGroup n F} (h : Similar α β) : Similar β α := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, ?_⟩
  have h1 : ((g⁻¹ : GeneralLinearGroup n F) : Matrix n n F) * (g : Matrix n n F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : (g : Matrix n n F) * ((g⁻¹ : GeneralLinearGroup n F) : Matrix n n F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc ((g⁻¹ : GeneralLinearGroup n F) : Matrix n n F) * (β : Matrix n n F)
      = ((g⁻¹ : GeneralLinearGroup n F) : Matrix n n F) * (β : Matrix n n F) *
          ((g : Matrix n n F) * ((g⁻¹ : GeneralLinearGroup n F) : Matrix n n F)) := by
        rw [h2, mul_one]
    _ = ((g⁻¹ : GeneralLinearGroup n F) : Matrix n n F) *
          ((β : Matrix n n F) * (g : Matrix n n F)) *
          ((g⁻¹ : GeneralLinearGroup n F) : Matrix n n F) := by simp only [mul_assoc]
    _ = ((g⁻¹ : GeneralLinearGroup n F) : Matrix n n F) *
          ((g : Matrix n n F) * (α : Matrix n n F)) *
          ((g⁻¹ : GeneralLinearGroup n F) : Matrix n n F) := by rw [← hg]
    _ = (((g⁻¹ : GeneralLinearGroup n F) : Matrix n n F) * (g : Matrix n n F)) *
          ((α : Matrix n n F) * ((g⁻¹ : GeneralLinearGroup n F) : Matrix n n F)) := by
        simp only [mul_assoc]
    _ = (α : Matrix n n F) * ((g⁻¹ : GeneralLinearGroup n F) : Matrix n n F) := by
        rw [h1, one_mul]

/-- The identity matrix is central in $SL_n(F)$, so it is excluded from the hypotheses. -/
@[category test, AMS 20]
theorem one_mem_center (F : Type) [Field F] (n : ℕ) :
    (1 : SpecialLinearGroup (Fin n) F) ∈ Subgroup.center (SpecialLinearGroup (Fin n) F) :=
  Subgroup.one_mem _

/--
Sanity check: for $n = 3$ over $\mathbb{F}_2$, the transvection
$\alpha = 1 + E_{12}$ is not central in
$SL_3(\mathbb{F}_2)$, so the hypotheses of Problem 16.21 are satisfiable.
-/
@[category test, AMS 20]
theorem transvection_not_mem_center :
    (⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], by decide⟩ : SpecialLinearGroup (Fin 3) (ZMod 2)) ∉
      Subgroup.center (SpecialLinearGroup (Fin 3) (ZMod 2)) := by
  intro h
  have hc : ∀ g : SpecialLinearGroup (Fin 3) (ZMod 2), g * _ = _ * g :=
    Subgroup.mem_center_iff.mp h
  have h1 := hc ⟨!![0, 1, 0; 1, 0, 0; 0, 0, 1], by decide⟩
  have h2 := congrArg (fun m : SpecialLinearGroup (Fin 3) (ZMod 2) ↦ m.1 0 0) h1
  revert h2
  decide

end Kourovka.«16.21»
