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

import Mathlib

open Filter Topology SimpleGraph

namespace Erdos574

section Definitions

variable {V : Type*}

def HasCyc (ℓ : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Set.InjOn f (Finset.range ℓ) ∧
    ∀ i < ℓ, G.Adj (f i) (f ((i + 1) % ℓ))

def CycFree (F : Set ℕ) (G : SimpleGraph V) : Prop :=
  ∀ ℓ ∈ F, 3 ≤ ℓ → ¬ HasCyc ℓ G

open Classical in
noncomputable def ex (n : ℕ) (F : Set ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), CycFree F G ∧ Fintype.card G.edgeSet = m}

def Fk (k : ℕ) : Set ℕ := {2 * k - 1, 2 * k}

end Definitions

section TuranProperties

open Classical in
lemma ex_bddAbove (n : ℕ) (F : Set ℕ) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n), CycFree F G ∧ Fintype.card G.edgeSet = m} := by
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro m ⟨G, _, rfl⟩
  exact Fintype.card_subtype_le _

open Classical in
lemma le_ex {n : ℕ} {F : Set ℕ} {G : SimpleGraph (Fin n)} (hG : CycFree F G) :
    Fintype.card G.edgeSet ≤ ex n F :=
  le_csSup (ex_bddAbove n F) ⟨G, hG, rfl⟩

lemma cycFree_of_iso {V W : Type*} {F : Set ℕ} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G' ≃g G) (hG : CycFree F G) : CycFree F G' := by
  intro ℓ hℓ h3 ⟨f, hinj, hadj⟩
  apply hG ℓ hℓ h3
  refine ⟨fun i => e (f i), ?_, ?_⟩
  · intro i hi j hj h_eq
    exact hinj hi hj (e.injective h_eq)
  · intro i hi
    exact e.map_adj_iff.mpr (hadj i hi)

lemma le_ex_of_card_eq {V : Type*} [Fintype V] {n : ℕ} {F : Set ℕ} {G : SimpleGraph V}
    (hcard : Fintype.card V = n) (hG : CycFree F G) :
    Fintype.card G.edgeSet ≤ ex n F := by
  let eqv : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let G' : SimpleGraph (Fin n) := G.comap eqv
  have h_iso : G' ≃g G := {
    toEquiv := eqv
    map_rel_iff' := Iff.rfl
  }
  have hG' : CycFree F G' := cycFree_of_iso h_iso hG
  let edgeEquiv : G'.edgeSet ≃ G.edgeSet := {
    toFun := fun s => ⟨Sym2.map eqv s.1, by
      rcases s with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b => exact he⟩
    invFun := fun s => ⟨Sym2.map eqv.symm s.1, by
      rcases s with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [G']
        simpa using he⟩
    left_inv := fun s => by
      rcases s with ⟨e, he⟩
      ext
      induction e using Sym2.ind with
      | _ a b => simp
    right_inv := fun s => by
      rcases s with ⟨e, he⟩
      ext
      induction e using Sym2.ind with
      | _ a b => simp
  }
  rw [← Fintype.card_congr edgeEquiv]
  exact le_ex hG'

end TuranProperties

section FNVConstruction

variable (p : ℕ) [Fact p.Prime]

abbrev F := ZMod p
abbrev L := F p × F p × F p
abbrev R := F p × F p × F p

def HAdj (u : L p) (v : R p) : Prop :=
  u.1 * v.1 = v.2.1 - u.2.1 ∧ u.1 * v.2.1 = v.2.2 - u.2.2

abbrev V := R p ⊕ (L p × Bool)

def GAdj : V p → V p → Prop
  | Sum.inl r, Sum.inr (u, _) => HAdj p u r
  | Sum.inr (u, _), Sum.inl r => HAdj p u r
  | _, _ => False

lemma GAdj_symm {x y : V p} (h : GAdj p x y) : GAdj p y x := by
  match x, y with
  | Sum.inl _, Sum.inl _ => exact False.elim h
  | Sum.inl _, Sum.inr (_, _) => exact h
  | Sum.inr (_, _), Sum.inl _ => exact h
  | Sum.inr (_, _), Sum.inr (_, _) => exact False.elim h

lemma GAdj_loopless {x : V p} (h : GAdj p x x) : False := by
  match x with
  | Sum.inl _ => exact h
  | Sum.inr (_, _) => exact h

def G : SimpleGraph (V p) where
  Adj := GAdj p
  symm := ⟨fun _ _ h => GAdj_symm p h⟩
  loopless := ⟨fun _ h => GAdj_loopless p h⟩

@[simp] lemma G_adj_inl_inr (r : R p) (u : L p) (t : Bool) :
    (G p).Adj (Sum.inl r) (Sum.inr (u, t)) ↔ HAdj p u r := Iff.rfl

@[simp] lemma G_adj_inr_inl (u : L p) (t : Bool) (r : R p) :
    (G p).Adj (Sum.inr (u, t)) (Sum.inl r) ↔ HAdj p u r := Iff.rfl

@[simp] lemma G_adj_inl_inl (r₁ r₂ : R p) :
    ¬ (G p).Adj (Sum.inl r₁) (Sum.inl r₂) := id

@[simp] lemma G_adj_inr_inr (x₁ x₂ : L p × Bool) :
    ¬ (G p).Adj (Sum.inr x₁) (Sum.inr x₂) := id

lemma hadj_eq_of_fst {u : L p} {v v' : R p}
    (h1 : HAdj p u v) (h2 : HAdj p u v') (hfst : v.1 = v'.1) : v = v' := by
  rcases u with ⟨a, b, c⟩
  rcases v with ⟨d, e, f⟩
  rcases v' with ⟨d', e', f'⟩
  rcases h1 with ⟨he, hf⟩
  rcases h2 with ⟨he', hf'⟩
  dsimp at hfst he hf he' hf'
  subst hfst
  have heq_e : e = e' := by
    calc e = (e - b) + b := by ring
      _ = a * d + b := by rw [← he]
      _ = (e' - b) + b := by rw [he']
      _ = e' := by ring
  subst heq_e
  have heq_f : f = f' := by
    calc f = (f - c) + c := by ring
      _ = a * e + c := by rw [← hf]
      _ = (f' - c) + c := by rw [hf']
      _ = f' := by ring
  subst heq_f
  rfl

lemma hadj_unique_u {u u' : L p} {v : R p}
    (h1 : HAdj p u v) (h2 : HAdj p u' v) (hfst : u.1 = u'.1) : u = u' := by
  rcases u with ⟨a, b, c⟩
  rcases u' with ⟨a', b', c'⟩
  rcases v with ⟨d, e, f⟩
  rcases h1 with ⟨he, hf⟩
  rcases h2 with ⟨he', hf'⟩
  dsimp at hfst he hf he' hf'
  subst hfst
  have heq_b : b = b' := by
    calc b = e - (e - b) := by ring
      _ = e - a * d := by rw [← he]
      _ = e - (e - b') := by rw [he']
      _ = b' := by ring
  subst heq_b
  have heq_c : c = c' := by
    calc c = f - (f - c) := by ring
      _ = f - a * e := by rw [← hf]
      _ = f - (f - c') := by rw [hf']
      _ = c' := by ring
  subst heq_c
  rfl

lemma hadj_C4_free {u u' : L p} {v v' : R p}
    (hu : u ≠ u') (hv : v ≠ v')
    (h11 : HAdj p u v) (h12 : HAdj p u v')
    (h21 : HAdj p u' v) (h22 : HAdj p u' v') : False := by
  have ha : u.1 ≠ u'.1 := fun h => hu (hadj_unique_u p h11 h21 h)
  have hd : v.1 ≠ v'.1 := fun h => hv (hadj_eq_of_fst p h11 h12 h)
  have h_prod : (u.1 - u'.1) * (v.1 - v'.1) = 0 := by
    calc (u.1 - u'.1) * (v.1 - v'.1)
        = (u.1 * v.1 - (v.2.1 - u.2.1)) - (u.1 * v'.1 - (v'.2.1 - u.2.1))
          - (u'.1 * v.1 - (v.2.1 - u'.2.1)) + (u'.1 * v'.1 - (v'.2.1 - u'.2.1)) := by ring
      _ = 0 := by rw [h11.1, h12.1, h21.1, h22.1]; ring
  rcases mul_eq_zero.mp h_prod with ha0 | hd0
  · exact ha (sub_eq_zero.mp ha0)
  · exact hd (sub_eq_zero.mp hd0)

lemma hadj_C6_free {u₁ u₂ u₃ : L p} {v₁ v₂ v₃ : R p}
    (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃) (hv₁₂ : v₁ ≠ v₂)
    (h11 : HAdj p u₁ v₁) (h12 : HAdj p u₁ v₂)
    (h22 : HAdj p u₂ v₂) (h23 : HAdj p u₂ v₃)
    (h33 : HAdj p u₃ v₃) (h31 : HAdj p u₃ v₁) : False := by
  have ha₁₂ : u₁.1 ≠ u₂.1 := fun h => hu₁₂ (hadj_unique_u p h12 h22 h)
  have ha₁₃ : u₁.1 ≠ u₃.1 := fun h => hu₁₃ (hadj_unique_u p h11 h31 h)
  have h_elim : (u₁.1 - u₃.1) * (u₂.1 - u₁.1) * (v₁.1 - v₂.1) = 0 := by
    calc (u₁.1 - u₃.1) * (u₂.1 - u₁.1) * (v₁.1 - v₂.1)
        = (u₂.1 + u₃.1) * ((u₁.1 * v₁.1 - (v₁.2.1 - u₁.2.1)) - (u₁.1 * v₂.1 - (v₂.2.1 - u₁.2.1))
            + (u₂.1 * v₂.1 - (v₂.2.1 - u₂.2.1)) - (u₂.1 * v₃.1 - (v₃.2.1 - u₂.2.1))
            + (u₃.1 * v₃.1 - (v₃.2.1 - u₃.2.1)) - (u₃.1 * v₁.1 - (v₁.2.1 - u₃.2.1)))
          - ((u₁.1 * v₁.2.1 - (v₁.2.2 - u₁.2.2)) - (u₁.1 * v₂.2.1 - (v₂.2.2 - u₁.2.2))
            + (u₂.1 * v₂.2.1 - (v₂.2.2 - u₂.2.2)) - (u₂.1 * v₃.2.1 - (v₃.2.2 - u₂.2.2))
            + (u₃.1 * v₃.2.1 - (v₃.2.2 - u₃.2.2)) - (u₃.1 * v₁.2.1 - (v₁.2.2 - u₃.2.2)))
          - u₁.1 * ((u₁.1 * v₁.1 - (v₁.2.1 - u₁.2.1)) - (u₁.1 * v₂.1 - (v₂.2.1 - u₁.2.1)))
          - u₂.1 * ((u₂.1 * v₂.1 - (v₂.2.1 - u₂.2.1)) - (u₂.1 * v₃.1 - (v₃.2.1 - u₂.2.1)))
          - u₃.1 * ((u₃.1 * v₃.1 - (v₃.2.1 - u₃.2.1)) - (u₃.1 * v₁.1 - (v₁.2.1 - u₃.2.1))) := by
            ring
      _ = 0 := by
            rw [h11.1, h12.1, h22.1, h23.1, h33.1, h31.1,
                h11.2, h12.2, h22.2, h23.2, h33.2, h31.2]
            ring
  rcases mul_eq_zero.mp h_elim with h_factors | hδ₁
  · rcases mul_eq_zero.mp h_factors with h13 | h21
    · exact ha₁₃ (sub_eq_zero.mp h13)
    · exact ha₁₂ (sub_eq_zero.mp h21).symm
  · exact hv₁₂ (hadj_eq_of_fst p h11 h12 (sub_eq_zero.mp hδ₁))

def G_side : V p → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

lemma G_adj_side_ne {x y : V p} (h : (G p).Adj x y) : G_side p x ≠ G_side p y := by
  match x, y with
  | Sum.inl _, Sum.inl _ => exact False.elim h
  | Sum.inl _, Sum.inr _ => simp [G_side]
  | Sum.inr _, Sum.inl _ => simp [G_side]
  | Sum.inr _, Sum.inr _ => exact False.elim h

lemma G_no_C5 : ¬ HasCyc 5 (G p) := by
  rintro ⟨f, _, hadj⟩
  have h01 := G_adj_side_ne p (hadj 0 (by decide))
  have h12 := G_adj_side_ne p (hadj 1 (by decide))
  have h23 := G_adj_side_ne p (hadj 2 (by decide))
  have h34 := G_adj_side_ne p (hadj 3 (by decide))
  have h40 := G_adj_side_ne p (hadj 4 (by decide))
  revert h01 h12 h23 h34 h40
  cases G_side p (f 0) <;> cases G_side p (f 1) <;> cases G_side p (f 2) <;>
    cases G_side p (f 3) <;> cases G_side p (f 4) <;> decide

lemma G_no_C6_alt (r₁ r₂ r₃ : R p) (x₁ x₂ x₃ : L p × Bool)
    (hr₁₂ : r₁ ≠ r₂) (hr₂₃ : r₂ ≠ r₃) (hr₃₁ : r₃ ≠ r₁)
    (hx₁₂ : x₁ ≠ x₂) (hx₂₃ : x₂ ≠ x₃) (hx₃₁ : x₃ ≠ x₁)
    (e1 : HAdj p x₁.1 r₁) (e2 : HAdj p x₁.1 r₂)
    (e3 : HAdj p x₂.1 r₂) (e4 : HAdj p x₂.1 r₃)
    (e5 : HAdj p x₃.1 r₃) (e6 : HAdj p x₃.1 r₁) : False := by
  by_cases hu₁₂ : x₁.1 = x₂.1
  · by_cases hu₁₃ : x₁.1 = x₃.1
    · have ht₁₂ : x₁.2 ≠ x₂.2 := fun h => hx₁₂ (Prod.ext hu₁₂ h)
      have ht₂₃ : x₂.2 ≠ x₃.2 := fun h => hx₂₃ (Prod.ext (hu₁₂.symm.trans hu₁₃) h)
      have ht₃₁ : x₃.2 ≠ x₁.2 := fun h => hx₃₁ (Prod.ext hu₁₃.symm h)
      revert ht₁₂ ht₂₃ ht₃₁
      cases x₁.2 <;> cases x₂.2 <;> cases x₃.2 <;> decide
    · have e4' : HAdj p x₁.1 r₃ := hu₁₂ ▸ e4
      exact hadj_C4_free p hu₁₃ hr₃₁.symm e1 e4' e6 e5
  · by_cases hu₂₃ : x₂.1 = x₃.1
    · have e6' : HAdj p x₂.1 r₁ := hu₂₃ ▸ e6
      exact hadj_C4_free p hu₁₂ hr₁₂ e1 e2 e6' e3
    · by_cases hu₃₁ : x₃.1 = x₁.1
      · have e5' : HAdj p x₁.1 r₃ := hu₃₁ ▸ e5
        exact hadj_C4_free p hu₁₂ hr₂₃ e2 e5' e3 e4
      · exact hadj_C6_free p hu₁₂ (Ne.symm hu₃₁) hr₁₂ e1 e2 e3 e4 e5 e6

lemma G_no_C6 : ¬ HasCyc 6 (G p) := by
  rintro ⟨f, hinj, hadj⟩
  have h0 : 0 ∈ Finset.range 6 := by decide
  have h1 : 1 ∈ Finset.range 6 := by decide
  have h2 : 2 ∈ Finset.range 6 := by decide
  have h3 : 3 ∈ Finset.range 6 := by decide
  have h4 : 4 ∈ Finset.range 6 := by decide
  have h5 : 5 ∈ Finset.range 6 := by decide
  have a01 : (G p).Adj (f 0) (f 1) := hadj 0 (by decide)
  have a12 : (G p).Adj (f 1) (f 2) := hadj 1 (by decide)
  have a23 : (G p).Adj (f 2) (f 3) := hadj 2 (by decide)
  have a34 : (G p).Adj (f 3) (f 4) := hadj 3 (by decide)
  have a45 : (G p).Adj (f 4) (f 5) := hadj 4 (by decide)
  have a50 : (G p).Adj (f 5) (f 0) := hadj 5 (by decide)
  match h_f0 : f 0, h_f1 : f 1, h_f2 : f 2, h_f3 : f 3, h_f4 : f 4, h_f5 : f 5 with
  | Sum.inl r₀, Sum.inl r_bad, _, _, _, _ =>
      rw [h_f0, h_f1] at a01; exact a01
  | Sum.inl _, Sum.inr x₁, Sum.inr x_bad, _, _, _ =>
      rw [h_f1, h_f2] at a12; exact a12
  | Sum.inl _, Sum.inr _, Sum.inl r₂, Sum.inl r_bad, _, _ =>
      rw [h_f2, h_f3] at a23; exact a23
  | Sum.inl _, Sum.inr _, Sum.inl _, Sum.inr x₂, Sum.inr x_bad, _ =>
      rw [h_f3, h_f4] at a34; exact a34
  | Sum.inl _, Sum.inr _, Sum.inl _, Sum.inr _, Sum.inl r₄, Sum.inl r_bad =>
      rw [h_f4, h_f5] at a45; exact a45
  | Sum.inl r₀, Sum.inr x₁, Sum.inl r₂, Sum.inr x₂, Sum.inl r₄, Sum.inr x₃ =>
      rw [h_f0, h_f1] at a01; rw [h_f1, h_f2] at a12; rw [h_f2, h_f3] at a23
      rw [h_f3, h_f4] at a34; rw [h_f4, h_f5] at a45; rw [h_f5, h_f0] at a50
      exact G_no_C6_alt p r₀ r₂ r₄ x₁ x₂ x₃
        (fun h => by have := hinj h0 h2 (by rw [h_f0, h_f2, h]); omega)
        (fun h => by have := hinj h2 h4 (by rw [h_f2, h_f4, h]); omega)
        (fun h => by have := hinj h4 h0 (by rw [h_f4, h_f0, h]); omega)
        (fun h => by have := hinj h1 h3 (by rw [h_f1, h_f3, h]); omega)
        (fun h => by have := hinj h3 h5 (by rw [h_f3, h_f5, h]); omega)
        (fun h => by have := hinj h5 h1 (by rw [h_f5, h_f1, h]); omega)
        a01 a12 a23 a34 a45 a50
  | Sum.inr x₀, Sum.inr x_bad, _, _, _, _ =>
      rw [h_f0, h_f1] at a01; exact a01
  | Sum.inr _, Sum.inl r₁, Sum.inl r_bad, _, _, _ =>
      rw [h_f1, h_f2] at a12; exact a12
  | Sum.inr _, Sum.inl _, Sum.inr x₂, Sum.inr x_bad, _, _ =>
      rw [h_f2, h_f3] at a23; exact a23
  | Sum.inr _, Sum.inl _, Sum.inr _, Sum.inl r₃, Sum.inl r_bad, _ =>
      rw [h_f3, h_f4] at a34; exact a34
  | Sum.inr _, Sum.inl _, Sum.inr _, Sum.inl _, Sum.inr x₄, Sum.inr x_bad =>
      rw [h_f4, h_f5] at a45; exact a45
  | Sum.inr x₀, Sum.inl r₁, Sum.inr x₂, Sum.inl r₃, Sum.inr x₄, Sum.inl r₅ =>
      rw [h_f0, h_f1] at a01; rw [h_f1, h_f2] at a12; rw [h_f2, h_f3] at a23
      rw [h_f3, h_f4] at a34; rw [h_f4, h_f5] at a45; rw [h_f5, h_f0] at a50
      exact G_no_C6_alt p r₁ r₃ r₅ x₂ x₄ x₀
        (fun h => by have := hinj h1 h3 (by rw [h_f1, h_f3, h]); omega)
        (fun h => by have := hinj h3 h5 (by rw [h_f3, h_f5, h]); omega)
        (fun h => by have := hinj h5 h1 (by rw [h_f5, h_f1, h]); omega)
        (fun h => by have := hinj h2 h4 (by rw [h_f2, h_f4, h]); omega)
        (fun h => by have := hinj h4 h0 (by rw [h_f4, h_f0, h]); omega)
        (fun h => by have := hinj h0 h2 (by rw [h_f0, h_f2, h]); omega)
        a12 a23 a34 a45 a50 a01

lemma G_cycfree : CycFree (Fk 3) (G p) := by
  intro ℓ hℓ _
  simp only [Fk, Set.mem_insert_iff, Set.mem_singleton_iff] at hℓ
  rcases hℓ with rfl | rfl
  · exact G_no_C5 p
  · exact G_no_C6 p

lemma G_card : Fintype.card (V p) = 3 * p ^ 3 := by
  simp only [V, R, L, F, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_bool]
  ring

lemma G_edges_ge : 2 * p ^ 4 ≤ Fintype.card (G p).edgeSet := by
  let vOf (u : L p) (d : F p) : R p :=
    (d, u.2.1 + u.1 * d, u.2.2 + u.1 * (u.2.1 + u.1 * d))
  let ι : L p × F p × Bool → Sym2 (V p) :=
    fun ⟨u, d, t⟩ => s(Sum.inr (u, t), Sum.inl (vOf u d))
  have h_mem : ∀ z, ι z ∈ (G p).edgeSet := by
    rintro ⟨⟨a, b, c⟩, d, t⟩
    simp only [ι, vOf, mem_edgeSet, G_adj_inr_inl, HAdj]
    constructor <;> ring
  let emb : L p × F p × Bool → (G p).edgeSet := fun z => ⟨ι z, h_mem z⟩
  have h_inj : Function.Injective emb := by
    rintro ⟨u₁, d₁, t₁⟩ ⟨u₂, d₂, t₂⟩ h_eq
    have h_sym : s(Sum.inr (u₁, t₁), Sum.inl (vOf u₁ d₁)) =
        s(Sum.inr (u₂, t₂), Sum.inl (vOf u₂ d₂)) := congrArg Subtype.val h_eq
    have h_mem1 : (Sum.inr (u₁, t₁) : V p) ∈ s(Sum.inr (u₂, t₂), Sum.inl (vOf u₂ d₂)) := by
      rw [← h_sym]
      exact Sym2.mem_mk_left _ _
    have h_mem2 : (Sum.inl (vOf u₁ d₁) : V p) ∈ s(Sum.inr (u₂, t₂), Sum.inl (vOf u₂ d₂)) := by
      rw [← h_sym]
      exact Sym2.mem_mk_right _ _
    rw [Sym2.mem_iff] at h_mem1 h_mem2
    rcases h_mem1 with h_ut | h_abs1
    · rcases h_mem2 with h_abs2 | h_v
      · cases h_abs2
      · injection h_ut with h_ut'
        injection h_ut' with hu ht
        injection h_v with hv
        have hd : d₁ = d₂ := congrArg Prod.fst hv
        subst hu hd ht
        rfl
    · cases h_abs1
  have h_card_dom : Fintype.card (L p × F p × Bool) = 2 * p ^ 4 := by
    simp only [L, F, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    ring
  rw [← h_card_dom]
  exact Fintype.card_le_of_injective emb h_inj

end FNVConstruction

section AsymptoticDisproof

lemma numeric_ineq {p : ℝ} (hp : 0 < p) :
    ((23 : ℝ) / 20) ^ 3 * ((3 * p ^ 3) / 2) ^ 4 ≤ (2 * p ^ 4) ^ 3 := by
  have hp12 : 0 ≤ p ^ 12 := pow_nonneg hp.le 12
  have h_diff : (2 * p ^ 4) ^ 3 - ((23 : ℝ) / 20) ^ 3 * ((3 * p ^ 3) / 2) ^ 4 =
      (38473 / 128000) * p ^ 12 := by ring
  linarith

lemma rpow_step {p : ℝ} (hp : 0 < p) :
    ((23 : ℝ) / 20) * ((3 * p ^ 3) / 2) ^ (1 + 1 / (3 : ℝ)) ≤ 2 * p ^ 4 := by
  have h_exp : (1 + 1 / (3 : ℝ)) = 4 / 3 := by norm_num
  rw [h_exp]
  have h_nonneg2 : 0 ≤ 2 * p ^ 4 := by positivity
  have h_cube :
      (((23 : ℝ) / 20) * ((3 * p ^ 3) / 2) ^ ((4 : ℝ) / 3)) ^ 3 ≤ (2 * p ^ 4) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast (((3 * p ^ 3) / 2) ^ ((4 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by positivity)]
    have h_four : ((4 : ℝ) / 3) * (3 : ℕ) = (4 : ℝ) := by norm_num
    rw [h_four, Real.rpow_ofNat]
    exact numeric_ineq hp
  exact le_of_pow_le_pow_left₀ (by decide) h_nonneg2 h_cube

lemma not_tendsto_one {u : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hfreq : ∀ n₀, ∃ N ≥ n₀, 1 + ε ≤ u N) :
    ¬ Tendsto u atTop (𝓝 1) := by
  intro hlim
  have h_ev : ∀ᶠ N in atTop, u N < 1 + ε :=
    hlim (Iio_mem_nhds (lt_add_of_pos_right 1 hε))
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨n₀, hn₀⟩ := h_ev
  obtain ⟨N, hN_ge, hN_big⟩ := hfreq n₀
  exact not_lt_of_ge hN_big (hn₀ N hN_ge)

theorem erdos574_false :
    ¬ ∀ k ≥ 2, Tendsto (fun n => (ex n (Fk k) : ℝ) / ((n : ℝ) / 2) ^ (1 + 1 / (k : ℝ)))
      atTop (𝓝 1) := by
  intro h_conj
  have h3 := h_conj 3 (by decide)
  apply not_tendsto_one (ε := (3 : ℝ) / 20) (by norm_num) _ h3
  intro n₀
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes n₀
  have : Fact p.Prime := ⟨hp_prime⟩
  let N := 3 * p ^ 3
  have hN_pos_nat : 0 < N := by
    have : 0 < p ^ 3 := pow_pos hp_prime.pos 3
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  let D : ℝ := ((N : ℝ) / 2) ^ (1 + 1 / (3 : ℝ))
  have hD_pos : 0 < D := by positivity
  refine ⟨N, ?_, ?_⟩
  · have hp_le_cube : p ≤ p ^ 3 := Nat.le_self_pow (by decide) p
    have h1 : p ≤ 3 * p ^ 3 := by omega
    exact hp_ge.trans h1
  · have h_edges_nat : 2 * p ^ 4 ≤ ex N (Fk 3) :=
      (G_edges_ge p).trans (le_ex_of_card_eq (G_card p) (G_cycfree p))
    have h_edges_real : (2 : ℝ) * (p : ℝ) ^ 4 ≤ (ex N (Fk 3) : ℝ) := by
      exact_mod_cast h_edges_nat
    have hN_real : (N : ℝ) = 3 * (p : ℝ) ^ 3 := by
      simp [N]
    have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have h_ineq : ((23 : ℝ) / 20) * D ≤ (ex N (Fk 3) : ℝ) := by
      dsimp [D]
      rw [hN_real]
      exact (rpow_step hp_real).trans h_edges_real
    have h_mul : ((23 : ℝ) / 20) * D * D⁻¹ ≤ (ex N (Fk 3) : ℝ) * D⁻¹ :=
      mul_le_mul_of_nonneg_right h_ineq (inv_nonneg.mpr hD_pos.le)
    rw [mul_assoc, mul_inv_cancel₀ hD_pos.ne', mul_one, ← div_eq_mul_inv] at h_mul
    have h_const : 1 + (3 : ℝ) / 20 = (23 : ℝ) / 20 := by norm_num
    rw [h_const]
    exact h_mul

end AsymptoticDisproof

end Erdos574
