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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Irreducible

@[expose] public section

/-!
# Irreducible complex characters of groups

This file defines `Representation.IsIrrCharacter`, the predicate that a function `χ : G → ℂ` is
the character of a finite-dimensional irreducible complex representation of `G`, together with
character degree extraction (`Representation.charDeg`) and basic transport lemmas.
-/

namespace Representation

/-- Predicate that $\chi : G \to \mathbb{C}$ is the character of a finite-dimensional irreducible
complex representation of $G$. -/
def IsIrrCharacter (G : Type*) [Group G] (χ : G → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)),
    Representation.IsIrreducible ρ ∧ χ = ρ.character

/-- The degree $\chi(1)$ of a complex character, extracted as a natural number via
`Nat.floor (χ 1).re`. -/
noncomputable def charDeg {G : Type*} [Group G] (χ : G → ℂ) : ℕ :=
  Nat.floor (χ 1).re

/-- For the character of a representation on `Fin d → ℂ`, `charDeg ρ.character = d`. -/
theorem charDeg_character {G : Type*} [Group G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) :
    charDeg ρ.character = d := by
  unfold charDeg Representation.character
  simp

/-- Pulling back an irreducible representation along a group isomorphism preserves
irreducibility. -/
theorem isIrreducible_comp_mulEquiv {G H : Type*} [Group G] [Group H]
    {d : ℕ} (e : G ≃* H) (ρ : Representation ℂ G (Fin d → ℂ))
    (hρ : Representation.IsIrreducible ρ) :
    Representation.IsIrreducible (ρ.comp e.symm.toMonoidHom) := by
  have : IsSimpleOrder (Subrepresentation ρ) := hρ
  have hnt : (⊥ : Subrepresentation (ρ.comp e.symm.toMonoidHom)) ≠ ⊤ := by
    intro h
    apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    ext v
    exact iff_of_eq (congrArg (fun S : Subrepresentation (ρ.comp e.symm.toMonoidHom) => v ∈ S.toSubmodule) h)
  have : Nontrivial (Subrepresentation (ρ.comp e.symm.toMonoidHom)) := ⟨⟨⊥, ⊤, hnt⟩⟩
  refine ⟨fun W => ?_⟩
  let W' : Subrepresentation ρ :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := fun g v hv => by
        have h := W.apply_mem_toSubmodule (e g) hv
        simpa [MonoidHom.comp_apply] using h }
  rcases eq_bot_or_eq_top W' with hbot | htop
  · left
    ext v
    exact iff_of_eq (congrArg (fun S : Subrepresentation ρ => v ∈ S.toSubmodule) hbot)
  · right
    ext v
    exact iff_of_eq (congrArg (fun S : Subrepresentation ρ => v ∈ S.toSubmodule) htop)

/-- The trivial character `fun _ => 1` is an irreducible complex character of any group `G`. -/
theorem isIrrCharacter_trivial (G : Type*) [Group G] :
    IsIrrCharacter G (fun _ => (1 : ℂ)) := by
  refine ⟨1, Representation.trivial ℂ G (Fin 1 → ℂ), ?_, ?_⟩
  · have hnt : (⊥ : Subrepresentation (Representation.trivial ℂ G (Fin 1 → ℂ))) ≠ ⊤ := by
      intro h
      have h1 : (fun _ : Fin 1 => (1 : ℂ)) ∈ (⊥ : Submodule ℂ (Fin 1 → ℂ)) := by
        have := iff_of_eq (congrArg (fun S : Subrepresentation (Representation.trivial ℂ G (Fin 1 → ℂ)) =>
          (fun _ : Fin 1 => (1 : ℂ)) ∈ S.toSubmodule) h)
        exact this.mpr _root_.trivial
      have h0 := congrFun ((Submodule.mem_bot ℂ).mp h1) 0
      exact one_ne_zero h0
    have : Nontrivial (Subrepresentation (Representation.trivial ℂ G (Fin 1 → ℂ))) := ⟨⟨⊥, ⊤, hnt⟩⟩
    refine ⟨fun W => ?_⟩
    by_cases h : W.toSubmodule = ⊥
    · left
      ext v
      exact iff_of_eq (congrArg (fun S : Submodule ℂ (Fin 1 → ℂ) => v ∈ S) h)
    · right
      obtain ⟨v, hvW, hv0⟩ : ∃ v ∈ W.toSubmodule, v ≠ 0 := by
        by_contra h'
        push Not at h'
        apply h
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨h' x, fun hx => hx ▸ W.toSubmodule.zero_mem⟩
      have hv0' : v 0 ≠ 0 := by
        intro hz
        apply hv0
        ext i
        rw [Fin.eq_zero i]
        exact hz
      ext w
      change w ∈ W.toSubmodule ↔ w ∈ (⊤ : Submodule ℂ (Fin 1 → ℂ))
      simp only [Submodule.mem_top, iff_true]
      have hw : w = (w 0 / v 0) • v := by
        ext i
        rw [Fin.eq_zero i]
        simp [div_mul_cancel₀ _ hv0']
      rw [hw]
      exact W.toSubmodule.smul_mem (w 0 / v 0) hvW
  · ext g
    simp [Representation.character, Representation.trivial]

end Representation
