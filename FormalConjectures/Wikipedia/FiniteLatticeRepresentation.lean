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
# Finite Lattice Representation Problem

Grätzer and Schmidt (1963) proved that every algebraic lattice—and in particular every finite
lattice—is isomorphic to the congruence lattice of some universal algebra. The *finite lattice
representation problem* (also known as the *finite congruence lattice problem*) asks whether every
finite lattice $L$ is isomorphic to the congruence lattice $\operatorname{Con}(\mathcal{A})$ of a
*finite* universal algebra $\mathcal{A}$.

Pálfy and Pudlák (1980) showed that this question is equivalent to asking whether every finite
lattice is isomorphic to an interval $[H, K]$ in the subgroup lattice $\operatorname{Sub}(G)$ of
some finite group $G$.

*References:*
- [Wikipedia: Finite lattice representation problem](https://en.wikipedia.org/wiki/Finite_lattice_representation_problem)
- G. Grätzer and E. T. Schmidt, *Characterizations of congruence lattices of abstract algebras*,
  Acta Sci. Math. (Szeged) **24** (1963), 34–59.
- P. P. Pálfy and P. Pudlák, *Congruence lattices of finite algebras and intervals in subgroup
  lattices of finite groups*, Algebra Universalis **11** (1980), 22–27.
-/

@[expose] public section

namespace FiniteLatticeRepresentation

/-- A universal algebra on a carrier type `A`, specified by a set of finitary operations for each
arity `n : ℕ`. -/
structure UniversalAlgebra (A : Type*) where
  /-- The set of `n`-ary operations on `A`, for each arity `n : ℕ`. -/
  ops : ∀ n : ℕ, Set ((Fin n → A) → A)

/-- The universal algebra on `A` with no operations. Its congruences are precisely the equivalence
relations on `A`. -/
def UniversalAlgebra.empty (A : Type*) : UniversalAlgebra A where
  ops _ := ∅

/-- A congruence on a universal algebra `𝒜` is an equivalence relation on the carrier `A` that is
compatible with every operation of `𝒜`. -/
@[ext]
structure Congruence {A : Type*} (𝒜 : UniversalAlgebra A) extends Setoid A where
  /-- Compatibility with every operation of `𝒜`. -/
  compat : ∀ {n : ℕ} {f : (Fin n → A) → A}, f ∈ 𝒜.ops n →
    ∀ x y : Fin n → A, (∀ i, r (x i) (y i)) → r (f x) (f y)

instance {A : Type*} (𝒜 : UniversalAlgebra A) : PartialOrder (Congruence 𝒜) :=
  PartialOrder.lift Congruence.toSetoid (fun _ _ h => Congruence.ext (by rw [h]))

instance {A : Type*} (𝒜 : UniversalAlgebra A) : InfSet (Congruence 𝒜) where
  sInf S :=
    { toSetoid := sInf (Congruence.toSetoid '' S)
      compat := fun {n f} hf x y hxy => by
        rw [Setoid.sInf_iff]
        rintro _ ⟨c, hc, rfl⟩
        exact c.compat hf x y (fun i => (Setoid.sInf_iff.mp (hxy i)) c.toSetoid ⟨c, hc, rfl⟩) }

instance {A : Type*} (𝒜 : UniversalAlgebra A) : CompleteLattice (Congruence 𝒜) :=
  completeLatticeOfInf (Congruence 𝒜) fun S =>
    ⟨fun c hc => sInf_le (s := Congruence.toSetoid '' S) ⟨c, hc, rfl⟩,
     fun _ hb => le_sInf (s := Congruence.toSetoid '' S) fun _ ⟨_, hc, hce⟩ => hce ▸ hb hc⟩

/-- Ordering on `Congruence 𝒜` is inclusion of the underlying equivalence relations. -/
@[category API, AMS 8]
theorem congruence_le_iff {A : Type*} {𝒜 : UniversalAlgebra A}
    (c₁ c₂ : Congruence 𝒜) :
    c₁ ≤ c₂ ↔ ∀ x y, c₁.r x y → c₂.r x y :=
  Setoid.le_def

/-- The one-element lattice `Unit` is isomorphic to the congruence lattice of the empty algebra on
`Unit`. -/
@[category test, AMS 8]
theorem represents_unit :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (𝒜 : UniversalAlgebra A),
      Nonempty (Unit ≃o Congruence 𝒜) := by
  refine ⟨Unit, inferInstance, inferInstance, UniversalAlgebra.empty Unit, ?_⟩
  have hsub : Subsingleton (Congruence (UniversalAlgebra.empty Unit)) :=
    ⟨fun c₁ c₂ => by
      ext x y
      cases x; cases y
      exact ⟨fun _ => c₂.refl (), fun _ => c₁.refl ()⟩⟩
  refine ⟨{
    toFun := fun _ => ⊥
    invFun := fun _ => ()
    left_inv := fun _ => rfl
    right_inv := fun c => hsub.elim _ _
    map_rel_iff' := by simp
  }⟩

/-- The two-element lattice `Bool` is isomorphic to the congruence lattice of the empty algebra on
`Bool`. -/
@[category test, AMS 8]
theorem represents_bool :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (𝒜 : UniversalAlgebra A),
      Nonempty (Bool ≃o Congruence 𝒜) := by
  open scoped Classical in
  let 𝒜 := UniversalAlgebra.empty Bool
  let botC : Congruence 𝒜 := ⟨⊥, fun hf => hf.elim⟩
  let topC : Congruence 𝒜 := ⟨⊤, fun hf => hf.elim⟩
  have hbot_lt_top : ¬ (topC ≤ botC) := by
    intro h
    have : botC.r false true := h trivial
    exact Bool.false_ne_true this
  refine ⟨Bool, inferInstance, inferInstance, 𝒜, ⟨{
    toFun := fun b => if b then topC else botC
    invFun := fun c => decide (c.r false true)
    left_inv := fun b => by
      cases b
      · simp [botC]
      · exact decide_eq_true trivial
    right_inv := fun c => by
      by_cases h : c.r false true
      · simp only [h, decide_true, ↓reduceIte]
        ext x y
        cases x <;> cases y
        · exact ⟨fun _ => c.refl false, fun _ => trivial⟩
        · exact ⟨fun _ => h, fun _ => trivial⟩
        · exact ⟨fun _ => c.symm h, fun _ => trivial⟩
        · exact ⟨fun _ => c.refl true, fun _ => trivial⟩
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        ext x y
        cases x <;> cases y
        · exact ⟨fun _ => c.refl false, fun _ => rfl⟩
        · exact ⟨fun h' => False.elim (Bool.false_ne_true h'), fun h' => False.elim (h h')⟩
        · exact ⟨fun h' => False.elim (Bool.false_ne_true h'.symm), fun h' => False.elim (h (c.symm h'))⟩
        · exact ⟨fun _ => c.refl true, fun _ => rfl⟩
    map_rel_iff' := by
      intro a b
      cases a <;> cases b
      · simp
      · simp [botC, topC, congruence_le_iff]
      · simp [hbot_lt_top]
      · simp
  }⟩⟩

/-- **Finite Lattice Representation Problem**:
Is every finite nonempty lattice isomorphic to the congruence lattice of some finite universal
algebra? -/
@[category research open, question, AMS 8]
theorem finite_lattice_representation :
    ∀ (L : Type) [Lattice L] [Fintype L] [Nonempty L],
      ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (𝒜 : UniversalAlgebra A),
        Nonempty (L ≃o Congruence 𝒜) := by
  sorry

/-- **Pálfy–Pudlák Subgroup-Lattice Interval Formulation** (1980):
Is every finite nonempty lattice isomorphic to an interval $[H, K]$ in the subgroup lattice of some
finite group $G$? Pálfy and Pudlák proved that this is equivalent to
`finite_lattice_representation`. -/
@[category research open, question, AMS 8 20]
theorem finite_lattice_representation.variants.subgroup_interval :
    ∀ (L : Type) [Lattice L] [Fintype L] [Nonempty L],
      ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H K : Subgroup G),
        H ≤ K ∧ Nonempty (L ≃o Set.Icc H K) := by
  sorry

/-- The two-element lattice `Bool` is isomorphic to the interval $[\bot, \top]$ in the subgroup
lattice of the cyclic group of order $2$. -/
@[category test, AMS 8 20]
theorem subgroup_interval_represents_bool :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H K : Subgroup G),
      H ≤ K ∧ Nonempty (Bool ≃o Set.Icc H K) := by
  open scoped Classical in
  let G := Multiplicative (ZMod 2)
  let g : G := Multiplicative.ofAdd 1
  have hne : g ≠ 1 := by decide
  have hx_cases : ∀ x : G, x = 1 ∨ x = g := by decide
  refine ⟨G, inferInstance, inferInstance, ⊥, ⊤, bot_le, ⟨{
    toFun := fun b => if b then ⟨⊤, bot_le, le_rfl⟩ else ⟨⊥, le_rfl, le_top⟩
    invFun := fun H => decide (g ∈ H.1)
    left_inv := fun b => by
      cases b
      · simp [hne]
      · simp
    right_inv := fun H => by
      ext x
      by_cases hx : g ∈ H.1
      · simp only [hx, decide_true, ↓reduceIte, Subgroup.mem_top, true_iff]
        rcases hx_cases x with rfl | rfl
        · exact H.1.one_mem
        · exact hx
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, Subgroup.mem_bot]
        constructor
        · rintro rfl; exact H.1.one_mem
        · intro hxH
          rcases hx_cases x with rfl | rfl
          · rfl
          · exact False.elim (hx hxH)
    map_rel_iff' := by
      intro a b
      cases a <;> cases b
      · simp
      · simp [Subtype.mk_le_mk]
      · change (⊤ : Subgroup G) ≤ ⊥ ↔ true ≤ false
        refine ⟨fun htop => ?_, fun h => nomatch h rfl⟩
        have : g ∈ (⊥ : Subgroup G) := htop (Subgroup.mem_top g)
        exact False.elim (hne (Subgroup.mem_bot.mp this))
      · simp
  }⟩⟩

end FiniteLatticeRepresentation
