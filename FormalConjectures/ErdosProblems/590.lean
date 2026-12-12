/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 590

*References:*
 - [erdosproblems.com/590](https://www.erdosproblems.com/590)
 - [Ch72] Chang, C. C., A partition theorem for the complete graph on {$\omega\sp{\omega }$}. J. Combinatorial Theory Ser. A (1972), 396-452.
 - [Sp57] Specker, Ernst, Teilmengen von Mengen mit Relationen. Comment. Math. Helv. (1957), 302-314.
 - [La73] Larson, Jean A., A short proof of a partition theorem for the ordinal {$\omega \sp{\omega }$}. Ann. Math. Logic (1973/74), 129-145.
-/

@[expose] public section

open Cardinal Ordinal

namespace Erdos590

universe u

set_option linter.style.formal_proof_palomar false in
/--
Let $α$ be the infinite ordinal $\omega^{\omega}$. It was proved by Chang [Ch72] that any red/blue
colouring of the edges of $K_α$ there is either a red $K_α$ or a blue $K_3$.
-/
@[category research solved, AMS 3, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/1268917deaaaa0d674f651287027baa26cea9920/src/latest/ErdosProblems/Erdos590.lean#L7928"]
theorem erdos_590 : OrdinalCardinalRamsey (ω ^ ω) (ω ^ ω) 3 := by
  sorry

/--
Specker [Sp57] proved that when $α=ω^2$ any red/blue
colouring of the edges of $K_α$ there is either a red $K_α$ or a blue $K_3$.
-/
@[category research solved, AMS 3]
theorem erdos_590.variants.two : OrdinalCardinalRamsey (ω ^ 2) (ω ^ 2) 3 := by
  sorry

/--
Specker [Sp57] proved that when $α=ω^n$ for $3≤ n < \omega$ then it is not the case that any
red/blue colouring of the edges of $K_α$ there is either a red $K_α$ or a blue $K_3$.
-/
@[category research solved, AMS 3]
theorem erdos_590.variants.ge_three_false {n : ℕ} (h : 3 ≤ n) :
    ¬ OrdinalCardinalRamsey (ω ^ n) (ω ^ n) 3 := by
  suffices ∀ (o : Ordinal), o = ω → ¬ OrdinalCardinalRamsey (o ^ n) (o ^ n) 3 from this ω rfl
  intro o ho hRam
  let R := (o ^ (n - 3 : ℕ)).ToType
  let N := ULift ℕ
  let U := Type _
  let _ : List U := [N, R]
  let T := Lex (N × Lex (N × Lex (N × R)))
  have hN : typeLT N = o := by simp [N, ho]
  have hmul : ∀ {α β : U} [LinearOrder α] [LinearOrder β]
      [IsWellOrder α (· < ·)] [IsWellOrder β (· < ·)],
      @Ordinal.type (Lex (α × β)) (· < ·)
        (inferInstanceAs (IsWellOrder (α × β) (Prod.Lex (· < ·) (· < ·)))) =
      (typeLT β) * (typeLT α) := Ordinal.type_prod_lex _ _
  have : IsWellOrder (Lex (N × R)) (· < ·) :=
    inferInstanceAs (IsWellOrder (N × R) (Prod.Lex (· < ·) (· < ·)))
  have : IsWellOrder (Lex (N × Lex (N × R))) (· < ·) :=
    inferInstanceAs (IsWellOrder (N × Lex (N × R)) (Prod.Lex (· < ·) (· < ·)))
  have : IsWellOrder T (· < ·) :=
    inferInstanceAs (IsWellOrder (N × Lex (N × Lex (N × R))) (Prod.Lex (· < ·) (· < ·)))
  have hT_type : typeLT T = o ^ n := by
    change @Ordinal.type (Lex (N × Lex (N × Lex (N × R)))) (· < ·) _ = o ^ n
    rw [hmul, hmul, hmul, hN, Ordinal.type_toType, ← pow_succ, ← pow_succ, ← pow_succ]
    congr 1; omega
  have ⟨e⟩ := Ordinal.type_eq.mp ((Ordinal.type_toType (o ^ n)).trans hT_type.symm)
  let B : T → T → Prop := fun x y =>
    x.2.1.down < y.1.down ∧ y.1.down < x.2.2.1.down ∧ x.2.2.1.down < y.2.1.down
  let blue : SimpleGraph (o ^ n).ToType := SimpleGraph.fromRel fun u v => u < v ∧ B (e u) (e v)
  rcases hRam blueᶜ blue isCompl_compl.symm with
    ⟨s, hs_clq, hs_type⟩ | ⟨s, hs_clq, hs_card⟩
  · have ⟨f₀⟩ := Ordinal.type_eq.mp (hT_type.trans hs_type.symm)
    let g : T ↪o T := OrderEmbedding.ofStrictMono (fun x => e (f₀ x).1)
      (fun _ _ hxy => e.map_rel_iff.mpr (f₀.map_rel_iff.mpr hxy))
    have hnoB : ∀ x y : T, x < y → ¬ B (g x) (g y) := fun x y hxy hB =>
      (hs_clq (f₀ x).2 (f₀ y).2 (ne_of_lt (f₀.map_rel_iff.mpr hxy))).2
        ⟨ne_of_lt (f₀.map_rel_iff.mpr hxy), Or.inl ⟨f₀.map_rel_iff.mpr hxy, hB⟩⟩
    have hunb : ∀ (X : U) [LinearOrder X] [IsWellOrder X (· < ·)] [Nonempty X]
        (φ : Lex (N × X) ↪o Lex (N × X)) (M : ℕ), ∃ p, M < (ofLex (φ p)).1.down := by
      intro X _ _ hne φ M; by_contra hle; push Not at hle
      let F : U := ULift (Fin (M + 1))
      have : IsWellOrder (Lex (N × X)) (· < ·) :=
        inferInstanceAs (IsWellOrder (N × X) (Prod.Lex (· < ·) (· < ·)))
      have : IsWellOrder (Lex (F × X)) (· < ·) :=
        inferInstanceAs (IsWellOrder (F × X) (Prod.Lex (· < ·) (· < ·)))
      let ψ : Lex (N × X) ↪o Lex (F × X) := OrderEmbedding.ofStrictMono
        (fun p => toLex
          (ULift.up ⟨(ofLex (φ p)).1.down, Nat.lt_succ_of_le (hle p)⟩, (ofLex (φ p)).2))
        (fun a b hab => by
          rcases Prod.Lex.lt_iff.mp (φ.strictMono hab) with h1 | ⟨h1, h2⟩
          · exact Prod.Lex.left _ _ h1
          · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨by simp [h1], h2⟩))
      have h1 : typeLT (Lex (N × X)) ≤ typeLT (Lex (F × X)) :=
        ψ.ltEmbedding.ordinal_type_le
      have hF : typeLT F = (M + 1 : ℕ) := by simp [F]
      rw [hmul, hmul, hN, ho, hF] at h1
      exact not_lt_of_ge h1 (mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 _)
        (pos_iff_ne_zero.mpr (Ordinal.type_ne_zero_iff_nonempty.mpr hne)))
    have hslice : ∀ (Y : U) [LinearOrder Y] [Nonempty Y]
        (φ : Lex (N × Lex (N × Y)) ↪o Lex (N × Lex (N × Y))) (a : ℕ),
        ∃ (A k₀ : ℕ) (φ' : Lex (N × Y) ↪o Lex (N × Y)),
          (∀ y : Y, (ofLex (φ (toLex (ULift.up a, toLex (ULift.up 0, y))))).1.down ≤ A) ∧
          ∀ (b : ℕ) (y : Y),
            φ (toLex (ULift.up a, toLex (ULift.up (b + k₀ + 1), y))) =
              toLex (ULift.up A, φ' (toLex (ULift.up b, y))) := by
      intro Y _ ⟨y₀⟩ φ a
      have hfst : ∀ {x y : Lex (N × Lex (N × Y))}, x ≤ y →
          (ofLex (φ x)).1.down ≤ (ofLex (φ y)).1.down := by
        intro x y hxy; rcases Prod.Lex.le_iff.mp (φ.monotone hxy) with h | ⟨h, _⟩
        · exact h.le
        · exact (congrArg ULift.down h).le
      let mk₂ : ℕ → ℕ → Y → Lex (N × Lex (N × Y)) := fun i j y =>
        toLex (ULift.up i, toLex (ULift.up j, y))
      let F : ℕ → ℕ := fun k => (ofLex (φ (mk₂ a k y₀))).1.down
      have hbdd : BddAbove (Set.range F) :=
        ⟨(ofLex (φ (mk₂ (a + 1) 0 y₀))).1.down, by
          rintro _ ⟨k, rfl⟩
          exact hfst (Prod.Lex.le_iff.mpr (Or.inl (Nat.lt_succ_self a)))⟩
      obtain ⟨k₀, hk₀⟩ := Nat.sSup_mem (⟨F 0, 0, rfl⟩ : (Set.range F).Nonempty) hbdd
      have hconst : ∀ b y, (ofLex (φ (mk₂ a (b + k₀ + 1) y))).1.down = F k₀ := fun b y =>
        le_antisymm
          ((hfst (show mk₂ a (b + k₀ + 1) y ≤ mk₂ a (b + k₀ + 2) y₀ from
            Prod.Lex.le_iff.mpr (Or.inr ⟨rfl,
              Prod.Lex.le_iff.mpr (Or.inl (Nat.lt_succ_self _))⟩))).trans
            (hk₀ ▸ le_csSup hbdd ⟨b + k₀ + 2, rfl⟩))
          (hfst (show mk₂ a k₀ y₀ ≤ mk₂ a (b + k₀ + 1) y from
            Prod.Lex.le_iff.mpr (Or.inr ⟨rfl,
              Prod.Lex.le_iff.mpr (Or.inl (show k₀ < b + k₀ + 1 by omega))⟩)))
      refine ⟨F k₀, k₀, OrderEmbedding.ofStrictMono
        (fun q => (ofLex (φ (mk₂ a ((ofLex q).1.down + k₀ + 1) (ofLex q).2))).2)
        (fun q₁ q₂ hq => by
          have hlt := φ.strictMono (show mk₂ a ((ofLex q₁).1.down + k₀ + 1) (ofLex q₁).2 <
              mk₂ a ((ofLex q₂).1.down + k₀ + 1) (ofLex q₂).2 by
            rcases Prod.Lex.lt_iff.mp hq with h1 | ⟨h1, h2⟩
            · exact Prod.Lex.right _ (Prod.Lex.left _ _
                (Nat.add_lt_add_right (Nat.add_lt_add_right h1 k₀) 1))
            · exact Prod.Lex.right _ (by rw [h1]; exact Prod.Lex.right _ h2))
          rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨_, h2⟩
          · exact absurd (ULift.ext _ _ ((hconst _ _).trans (hconst _ _).symm)) (ne_of_lt h1)
          · exact h2),
        fun y => (hfst (show mk₂ a 0 y ≤ mk₂ a 1 y₀ from
          Prod.Lex.le_iff.mpr (Or.inr ⟨rfl,
            Prod.Lex.le_iff.mpr (Or.inl Nat.zero_lt_one)⟩))).trans
          (hk₀ ▸ le_csSup hbdd ⟨1, rfl⟩),
        fun b y => by
          apply Equiv.injective ofLex
          exact Prod.ext (ULift.ext _ _ (hconst b y)) rfl⟩
    have hr0 : Nonempty R := Ordinal.type_ne_zero_iff_nonempty.mp
      (ne_of_gt (by rw [Ordinal.type_toType, ho]; exact pow_pos Ordinal.omega0_pos _))
    obtain ⟨r₀⟩ := hr0
    have : Nonempty R := ⟨r₀⟩
    have : Nonempty (Lex (N × R)) := ⟨toLex (ULift.up 0, r₀)⟩
    have : Nonempty (Lex (N × Lex (N × R))) := ⟨toLex (ULift.up 0, toLex (ULift.up 0, r₀))⟩
    obtain ⟨A₀, k₀, g₁, _, hg₁⟩ := hslice (Lex (N × R)) g 0
    obtain ⟨B₀, c₀, g₂, _, hg₂⟩ := hslice R g₁ 0
    obtain ⟨p, hp⟩ := hunb (Lex (N × Lex (N × R))) g B₀
    let a' := (ofLex p).1.down + 1
    obtain ⟨A', b', g₃, hA', hg₃⟩ := hslice (Lex (N × R)) g a'
    have hB0_A' : B₀ < A' := by
      let p' : T := toLex (ULift.up a', toLex (ULift.up 0, toLex (ULift.up 0, r₀)))
      have hp' : (ofLex (g p)).1.down ≤ (ofLex (g p')).1.down := by
        rcases Prod.Lex.le_iff.mp (g.monotone (show p ≤ p' from
          Prod.Lex.le_iff.mpr (Or.inl (Nat.lt_succ_self _)))) with h | ⟨h, _⟩
        · exact h.le
        · exact (congrArg ULift.down h).le
      exact hp.trans_le (hp'.trans (hA' (toLex (ULift.up 0, r₀))))
    obtain ⟨q₁, hq₁⟩ := hunb R g₂ A'
    obtain ⟨q₂, hq₂⟩ := hunb (Lex (N × R)) g₃ (ofLex (g₂ q₁)).1.down
    exact hnoB (toLex (ULift.up 0, toLex (ULift.up (0 + k₀ + 1),
        toLex (ULift.up ((ofLex q₁).1.down + c₀ + 1), (ofLex q₁).2))))
      (toLex (ULift.up a', toLex (ULift.up ((ofLex q₂).1.down + b' + 1), (ofLex q₂).2)))
      (Prod.Lex.left _ _ (Nat.succ_pos _))
      (by simp only [B, hg₁, hg₂, hg₃]; exact ⟨hB0_A', hq₁, hq₂⟩)
  · have hfin : s.Finite := Cardinal.lt_aleph0_iff_set_finite.mp
      (hs_card.trans_lt (Cardinal.natCast_lt_aleph0 (n := 3)))
    have hcard : hfin.toFinset.card = 3 := Nat.cast_injective
      ((show (#s : Cardinal) = hfin.toFinset.card by
        simpa [Set.Finite.coe_toFinset] using
          Cardinal.mk_coe_finset (s := hfin.toFinset)).symm.trans hs_card)
    obtain ⟨a, b, c, hEq⟩ :=
      List.length_eq_three.mp ((Finset.length_sort (· ≤ ·)).trans hcard)
    have hpw := Finset.pairwise_sort hfin.toFinset (· ≤ ·)
    have hnd := Finset.sort_nodup hfin.toFinset (· ≤ ·)
    rw [hEq] at hpw hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.nodup_cons, not_or] at hpw hnd
    have hab : a < b := lt_of_le_of_ne hpw.1.1 hnd.1.1
    have hbc : b < c := lt_of_le_of_ne hpw.2.1 hnd.2.1
    have hac : a < c := hab.trans hbc
    have hmem : ∀ z ∈ [a, b, c], z ∈ s := fun z hz => by
      simpa [← hEq, Finset.mem_sort] using hz
    have h1 := (hs_clq (hmem a (by simp)) (hmem b (by simp)) (ne_of_lt hab)).2
    have h2 := (hs_clq (hmem b (by simp)) (hmem c (by simp)) (ne_of_lt hbc)).2
    have h3 := (hs_clq (hmem a (by simp)) (hmem c (by simp)) (ne_of_lt hac)).2
    rcases h1 with ⟨_, hB1⟩ | ⟨h', _⟩; ·
      rcases h2 with ⟨_, hB2⟩ | ⟨h', _⟩; ·
        rcases h3 with ⟨_, hB3⟩ | ⟨h', _⟩; · omega
        · exact not_lt_of_gt hac h'
      · exact not_lt_of_gt hbc h'
    · exact not_lt_of_gt hab h'

/--
Let m be a finite cardinal $< \omega$. Let $α$ be the infinite ordinal $\omega^{\omega}$.
It was proved by Milnor that any red/blue colouring of the edges of $K_α$ there is either a
red $K_α$ or a blue $K_3$. A shorter proof was found by Larson [La73]
-/
@[category research solved, AMS 3]
theorem erdos_590.variants.finite_cardinal (m : ℕ) : OrdinalCardinalRamsey (ω ^ ω) (ω ^ ω) m := by
  sorry

end Erdos590
