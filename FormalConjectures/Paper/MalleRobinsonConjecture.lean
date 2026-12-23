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
# The Malle–Robinson Conjecture on Irreducible Brauer Characters

Let $B$ be a $p$-block of a finite group $G$, with defect group $D$. Write $\ell(B)$ for the
number of irreducible Brauer characters in $B$, and write $s(B)$ for the sectional $p$-rank of
$D$: the largest rank of an elementary abelian section of $D$. Malle and Robinson conjectured
$$\ell(B) \le p^{s(B)}.$$
They proved the strict inequality $\ell(B) < p^{s(B)}$ when $G$ is $p$-solvable and $D$ is
nontrivial, and they verified the conjecture for several families of blocks of nearly simple
groups. The general case remains open.

The sectional rank of the trivial group is $0$. For a finite $p$-group it is also the maximum,
over subgroups, of the minimal number of generators.

Blocks and defect groups are recorded by Osima's idempotent criterion and Brauer's
defect-class characterization. The count $\ell(B)$ is the number of isomorphism classes of
simple modules of the block algebra over an algebraic closure of $\mathbb{F}_p$.

*References:*
- G. Malle and G. R. Robinson, *On the number of simple modules in a block of a finite
  group*, J. Algebra **475** (2017), 423–438; [arXiv:1512.05991](https://arxiv.org/abs/1512.05991).
- R. Brauer, *On the structure of blocks of characters of finite groups*, Lecture Notes in
  Math. **372** (1974), 103–130.
- I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press, 1976, Ch. 15.
-/

@[expose] public section

open Polynomial

namespace MalleRobinsonConjecture

open PBlock


/-- A section $K/N$ of $D$ is elementary abelian of order $p^r$ when $N \trianglelefteq K \le D$,
$K/N$ is commutative of exponent dividing $p$, and $|K/N| = p^r$. -/
def HasElementaryAbelianSection (p : ℕ) (D : Type*) [Group D] (r : ℕ) : Prop :=
  ∃ (K : Subgroup D) (N : Subgroup K) (_ : N.Normal),
    (∀ x y : K ⧸ N, x * y = y * x) ∧ (∀ x : K ⧸ N, x ^ p = 1) ∧ Nat.card (K ⧸ N) = p ^ r

/-- The sectional $p$-rank of a finite group: the largest $r$ for which the group has an
elementary abelian section of order $p^r$. The bound $r \le |D|$ keeps the supremum finite. -/
noncomputable def sectionalPRank (p : ℕ) (D : Type*) [Group D] [Fintype D] : ℕ :=
  sSup { r : ℕ | r ≤ Nat.card D ∧ HasElementaryAbelianSection p D r }

/-- Subgroups of finite groups are finite. -/
noncomputable instance {G : Type*} [Group G] [Fintype G] {H : Subgroup G} : Fintype H :=
  Fintype.ofFinite H

/-- The quotient of a group by the trivial subgroup has the same cardinality as the group. -/
@[category API, AMS 20]
theorem card_quotient_bot {G : Type*} [Group G] :
    Nat.card (G ⧸ (⊥ : Subgroup G)) = Nat.card G :=
  Nat.card_congr QuotientGroup.quotientBot.toEquiv

/-- The trivial group has an elementary abelian section of order $p^0$. -/
@[category API, AMS 20]
theorem hasElementaryAbelianSection_zero (p : ℕ) (D : Type*) [Group D] :
    HasElementaryAbelianSection p D 0 := by
  refine ⟨⊥, ⊥, inferInstance, ?_, ?_, ?_⟩
  · intro x y
    have hbot : ∀ u : (⊥ : Subgroup D), (u : D) = 1 := fun u =>
      Subgroup.mem_bot.mp u.property
    have : Subsingleton ((⊥ : Subgroup D) ⧸ (⊥ : Subgroup (⊥ : Subgroup D))) :=
      ⟨fun a b => Quotient.inductionOn₂ a b fun u v =>
        congrArg _ (Subtype.ext ((hbot u).trans (hbot v).symm))⟩
    exact this.elim _ _
  · intro x
    have hx : x = 1 := by
      refine Quotient.inductionOn x fun u => ?_
      apply congrArg (Quotient.mk _)
      exact Subtype.ext (Subgroup.mem_bot.mp u.property)
    simp [hx]
  · have hbot : ∀ u : (⊥ : Subgroup D), (u : D) = 1 := fun u =>
      Subgroup.mem_bot.mp u.property
    have hsub : Subsingleton ((⊥ : Subgroup D) ⧸ (⊥ : Subgroup (⊥ : Subgroup D))) :=
      ⟨fun a b => Quotient.inductionOn₂ a b fun u v =>
        congrArg _ (Subtype.ext ((hbot u).trans (hbot v).symm))⟩
    have hne : Nonempty ((⊥ : Subgroup D) ⧸ (⊥ : Subgroup (⊥ : Subgroup D))) := ⟨1⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩, pow_zero]

/-- An elementary abelian section of order $p^r$ forces $p^r \le |D|$. -/
@[category API, AMS 20]
theorem pow_le_card_of_section {p : ℕ} {D : Type*} [Group D] [Fintype D] {r : ℕ}
    (h : HasElementaryAbelianSection p D r) : p ^ r ≤ Nat.card D := by
  obtain ⟨K, N, _, _, _, hcard⟩ := h
  have hdiv : Nat.card (K ⧸ N) ∣ Nat.card K := Subgroup.card_quotient_dvd_card N
  have hK : Nat.card K ∣ Nat.card D := Subgroup.card_subgroup_dvd_card K
  have : p ^ r ∣ Nat.card D := by
    rw [← hcard]
    exact hdiv.trans hK
  exact Nat.le_of_dvd Nat.card_pos this

/-- The trivial group has sectional $p$-rank $0$. -/
@[category test, AMS 20]
theorem sectionalPRank_punit (p : ℕ) [Fact p.Prime] : sectionalPRank p PUnit = 0 := by
  let s : Set ℕ := { r | r ≤ Nat.card PUnit ∧ HasElementaryAbelianSection p PUnit r }
  have hmem : 0 ∈ s := ⟨Nat.zero_le _, hasElementaryAbelianSection_zero p PUnit⟩
  have hle : ∀ r ∈ s, r ≤ 0 := by
    intro r hr
    have hpow : p ^ r ≤ 1 := by
      simpa using pow_le_card_of_section hr.2
    have : p ^ r = 1 :=
      (Nat.le_one_iff_eq_zero_or_eq_one.mp hpow).resolve_left (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    by_contra hr0
    have hr : 1 ≤ r := Nat.succ_le_of_lt (Nat.lt_of_not_ge hr0)
    have hp_le : p ≤ p ^ r := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hr) p
    have : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  exact le_antisymm (csSup_le ⟨0, hmem⟩ hle) (Nat.zero_le _)

/-- A cyclic group of order $p^n$ with $n \ge 1$ has sectional $p$-rank at least $1$. -/
@[category test, AMS 20]
theorem one_le_sectionalPRank_cyclic (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    1 ≤ sectionalPRank p (Multiplicative (ZMod (p ^ n))) := by
  let D := Multiplicative (ZMod (p ^ n))
  have hcard : Nat.card D = p ^ n := by
    simp [D, Nat.card_eq_fintype_card, ZMod.card]
  have hdvd : p ∣ Nat.card D := by
    rw [hcard]
    exact dvd_pow_self p (Nat.ne_of_gt hn)
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := D) p hdvd
  let K : Subgroup D := Subgroup.zpowers g
  have hKcard : Nat.card K = p := by
    let : Fintype (Subgroup.zpowers g) :=
      (Subgroup.zpowers g).instFintypeSubtypeMemOfDecidablePred
    have hF : Fintype.card (Subgroup.zpowers g) = p :=
      (Fintype.card_zpowers (x := g)).trans hg
    rw [show K = Subgroup.zpowers g from rfl, Nat.card_eq_fintype_card, hF]
  have hquot : Nat.card (K ⧸ (⊥ : Subgroup K)) = p := by
    rw [card_quotient_bot, hKcard]
  have hsec : HasElementaryAbelianSection p D 1 := by
    refine ⟨K, ⊥, inferInstance, ?_, ?_, ?_⟩
    · intro x y
      have : IsCyclic K := inferInstance
      exact mul_comm x y
    · intro x
      have hx : orderOf x ∣ p := by
        simpa [hquot] using orderOf_dvd_natCard x
      exact orderOf_dvd_iff_pow_eq_one.mp hx
    · simp [hquot]
  have hmem : 1 ∈ { r : ℕ | r ≤ Nat.card D ∧ HasElementaryAbelianSection p D r } := by
    refine ⟨?_, hsec⟩
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have : 1 ≤ p ^ n := hp1.trans (Nat.le_pow hn)
    have hcardF : Fintype.card D = p ^ n := by
      simpa [Nat.card_eq_fintype_card] using hcard
    simpa [hcardF] using this
  exact le_csSup ⟨Nat.card D, fun r hr => hr.1⟩ hmem

/-- The elementary abelian group of order $p^2$ has sectional $p$-rank $2$. -/
@[category test, AMS 20]
theorem sectionalPRank_elemAbelian_two (p : ℕ) [Fact p.Prime] :
    sectionalPRank p (Multiplicative (ZMod p) × Multiplicative (ZMod p)) = 2 := by
  let D := Multiplicative (ZMod p) × Multiplicative (ZMod p)
  have hp : p.Prime := Fact.out
  have hcard : Nat.card D = p ^ 2 := by
    simp [D, Nat.card_eq_fintype_card, ZMod.card, pow_two]
  have hsec : HasElementaryAbelianSection p D 2 := by
    refine ⟨⊤, ⊥, inferInstance, ?_, ?_, ?_⟩
    · intro x y
      exact mul_comm x y
    · intro x
      let y : D := Subgroup.topEquiv (QuotientGroup.quotientBot x)
      have hy : y ^ p = 1 := by
        apply Prod.ext
        · apply Multiplicative.toAdd.injective
          change p • Multiplicative.toAdd y.1 = 0
          simp
        · apply Multiplicative.toAdd.injective
          change p • Multiplicative.toAdd y.2 = 0
          simp
      have hx : QuotientGroup.quotientBot x ^ p = 1 := by
        apply Subtype.ext
        change (y ^ p : D) = 1
        exact hy
      exact (QuotientGroup.quotientBot (G := (⊤ : Subgroup D))).injective (by
        simpa using hx)
    · have htop : Nat.card (⊤ : Subgroup D) = Nat.card D :=
        Nat.card_congr Subgroup.topEquiv.toEquiv
      rw [card_quotient_bot, htop, hcard, pow_two]
  have hmem : 2 ∈ { r : ℕ | r ≤ Nat.card D ∧ HasElementaryAbelianSection p D r } := by
    refine ⟨?_, hsec⟩
    have : Fintype.card D = p ^ 2 := by
      simpa [Nat.card_eq_fintype_card] using hcard
    have hp2 : 2 ≤ p ^ 2 := by
      have : 2 ≤ p := (Fact.out : p.Prime).two_le
      exact this.trans (Nat.le_pow (by decide : 1 ≤ 2))
    simpa [this] using hp2
  have hle : ∀ r ∈ { r : ℕ | r ≤ Nat.card D ∧ HasElementaryAbelianSection p D r }, r ≤ 2 := by
    intro r hr
    have hpow : p ^ r ≤ Nat.card D := pow_le_card_of_section hr.2
    have : p ^ r ≤ p ^ 2 := hcard ▸ hpow
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp this
  exact le_antisymm (csSup_le ⟨2, hmem⟩ hle) (le_csSup ⟨Nat.card D, fun r hr => hr.1⟩ hmem)

/-- The sectional $p$-rank satisfies $p^{s_p(D)} \le |D|$. -/
@[category test, AMS 20]
theorem pow_sectionalPRank_le_card (p : ℕ) (D : Type*) [Group D] [Fintype D] :
    p ^ sectionalPRank p D ≤ Nat.card D := by
  have hne : { r : ℕ | r ≤ Nat.card D ∧ HasElementaryAbelianSection p D r }.Nonempty :=
    ⟨0, Nat.zero_le _, hasElementaryAbelianSection_zero p D⟩
  have hbdd : BddAbove { r : ℕ | r ≤ Nat.card D ∧ HasElementaryAbelianSection p D r } :=
    ⟨Nat.card D, fun r hr => hr.1⟩
  have hmem : sectionalPRank p D ∈
      { r : ℕ | r ≤ Nat.card D ∧ HasElementaryAbelianSection p D r } :=
    Nat.sSup_mem hne hbdd
  exact pow_le_card_of_section hmem.2

/-- If the defect group is trivial, then $s_p(D) = 0$, so the Malle–Robinson bound reads
$1 \le p^0$. -/
@[category test, AMS 20]
theorem malle_robinson_defect_zero (p : ℕ) [Fact p.Prime] (D : Type*) [Group D] [Fintype D]
    (hD : Fintype.card D = 1) : 1 ≤ p ^ sectionalPRank p D := by
  have hcard : Nat.card D = 1 := by simpa [Nat.card_eq_fintype_card] using hD
  have hpow : p ^ sectionalPRank p D ≤ 1 := hcard ▸ pow_sectionalPRank_le_card p D
  have hone : p ^ sectionalPRank p D = 1 :=
    (Nat.le_one_iff_eq_zero_or_eq_one.mp hpow).resolve_left
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  simp [hone]

/-- **Malle–Robinson Conjecture** (2017). If $B$ is a $p$-block with defect group $D$, then
$\ell(B) \le p^{s_p(D)}$. -/
@[category research open, AMS 20]
theorem malle_robinson_conjecture {G : Type} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) (D : Subgroup G)
    (hB : IsPBlock p P B) (hD : IsDefectGroup p P B D) :
    numBrauerIrr p P hP hpP B ≤ p ^ sectionalPRank p D := by
  sorry


/-- For the trivial group `Unit`, the unique $p$-block `{fun _ => 1}` has exactly one
irreducible Brauer character (`numBrauerIrr = 1`). -/
@[category test, AMS 20]
theorem numBrauerIrr_unit (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P) :
    numBrauerIrr p P hP hpP ({fun _ : Unit => (1 : ℂ)} : Finset (Unit → ℂ)) = 1 := by
  let B : Finset (Unit → ℂ) := {fun _ => 1}
  have hcoeff : blockIdempotentCoeff B () = 1 := by
    simp [B, blockIdempotentCoeff]
  have h1mem : InLocalRing P (1 : ℂ) :=
    ⟨1, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h), by simp⟩
  have hred1 : reduceLocal p P hP hpP 1 = 1 := by
    unfold reduceLocal
    rw [dite_eq_left h1mem]
    dsimp only
    have hspec := Classical.choose_spec (Classical.choose_spec h1mem)
    have hab : Classical.choose h1mem = Classical.choose (Classical.choose_spec h1mem) :=
      Subtype.ext (by simpa using hspec.2.symm)
    have hb0 : residueHom p P hP hpP
        (Ideal.Quotient.mk P (Classical.choose (Classical.choose_spec h1mem))) ≠ 0 := by
      let : Field (AlgIntRing ⧸ P) := Ideal.Quotient.field P
      have hmk : Ideal.Quotient.mk P (Classical.choose (Classical.choose_spec h1mem)) ≠ 0 := by
        intro h
        exact hspec.1 ((Ideal.Quotient.eq_zero_iff_mem (I := P)).mp h)
      exact (RingHom.injective (residueHom p P hP hpP)).ne_iff' (map_zero _) |>.mpr hmk
    rw [congrArg (fun x => residueHom p P hP hpP (Ideal.Quotient.mk P x)) hab, mul_inv_cancel₀ hb0]
  have hidem : modularBlockIdempotent p P hP hpP B = 1 := by
    unfold modularBlockIdempotent
    rw [Fintype.sum_unique]
    change MonoidAlgebra.single (1 : Unit)
      (reduceLocal p P hP hpP (blockIdempotentCoeff B ())) = 1
    rw [hcoeff, hred1, ← MonoidAlgebra.one_def]
  let trivRep : ModRep p Unit := ⟨1, Representation.trivial (ModField p) Unit (Fin 1 → ModField p)⟩
  have htriv_irr : Representation.IsIrreducible trivRep.2 := by
    have hnt : Nontrivial (Subrepresentation trivRep.2) := by
      refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
      have hmem : (fun _ : Fin 1 => (1 : ModField p)) ∈ (⊤ : Subrepresentation trivRep.2) :=
        trivial
      rw [← h] at hmem
      have : (1 : ModField p) = 0 := congrFun hmem 0
      exact one_ne_zero this
    refine ⟨?_⟩
    intro W
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      ext v
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
        by_contra h
        push Not at h
        apply hW
        ext u
        exact ⟨fun hu => h u hu, fun hu => (show u = 0 from hu).symm ▸ W.toSubmodule.zero_mem⟩

      have hw0' : w 0 ≠ 0 := by
        intro h0
        apply hw0
        ext i
        fin_cases i
        exact h0
      have hsmul : (v 0 * (w 0)⁻¹) • w = v := by
        ext i
        fin_cases i
        simp [hw0']
      rw [← hsmul]
      exact W.toSubmodule.smul_mem _ hwW
  have htriv_mem : BelongsToBlock p P hP hpP B trivRep :=
    ⟨htriv_irr, by rw [hidem, map_one]⟩
  have h1_in : 1 ∈ { n : ℕ | ∃ f : Fin n → ModRep p Unit,
      (∀ i, BelongsToBlock p P hP hpP B (f i)) ∧
      (∀ ρ, BelongsToBlock p P hP hpP B ρ → ∃ i, ModRepEquiv ρ (f i)) ∧
      ∀ i j, ModRepEquiv (f i) (f j) → i = j } := by
    refine ⟨fun _ => trivRep, fun _ => htriv_mem, ?_, fun i j _ => Subsingleton.elim i j⟩
    intro ρ hρ
    refine ⟨0, ?_⟩
    have : Representation.IsIrreducible ρ.2 := hρ.1
    have hd1 : ρ.1 = 1 := by
      have hpos : 0 < ρ.1 := by
        by_contra h0
        have hd0 : ρ.1 = 0 := by omega
        have : Subsingleton (Fin ρ.1 → ModField p) := by rw [hd0]; infer_instance
        have hsub : Subsingleton (Subrepresentation ρ.2) :=
          ⟨fun W₁ W₂ => by ext v; simp [Subsingleton.elim v 0]⟩
        exact not_subsingleton (Subrepresentation ρ.2) hsub
      by_contra hne1
      have h2 : 2 ≤ ρ.1 := by omega
      let e0 : Fin ρ.1 → ModField p := Pi.single ⟨0, hpos⟩ 1
      let e1 : Fin ρ.1 → ModField p := Pi.single ⟨1, by omega⟩ 1
      let W : Subrepresentation ρ.2 :=
        { toSubmodule := Submodule.span (ModField p) {e0}
          apply_mem_toSubmodule := fun g v hv => by
            have hg : g = 1 := Subsingleton.elim g 1
            rw [hg, map_one]
            exact hv }
      rcases IsSimpleOrder.eq_bot_or_eq_top W with hbot | htop
      · have hmem : e0 ∈ W := Submodule.subset_span (Set.mem_singleton e0)
        rw [hbot] at hmem
        have : e0 ⟨0, hpos⟩ = 0 := congrFun hmem ⟨0, hpos⟩
        simp [e0] at this
      · have hmem : e1 ∈ W.toSubmodule := by rw [htop]; trivial
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        have : c * e0 ⟨1, by omega⟩ = e1 ⟨1, by omega⟩ := congrFun hc ⟨1, by omega⟩
        simp [e0, e1] at this
    have eLin : (Fin ρ.1 → ModField p) ≃ₗ[ModField p] (Fin 1 → ModField p) :=
      LinearEquiv.funCongrLeft (ModField p) (ModField p) (finCongr hd1.symm)
    refine ⟨Representation.Equiv.mk eLin fun g => ?_⟩
    have hg : g = 1 := Subsingleton.elim g 1
    rw [hg, map_one, map_one]
    ext v i
    simp
  have h0_notin : 0 ∉ { n : ℕ | ∃ f : Fin n → ModRep p Unit,
      (∀ i, BelongsToBlock p P hP hpP B (f i)) ∧
      (∀ ρ, BelongsToBlock p P hP hpP B ρ → ∃ i, ModRepEquiv ρ (f i)) ∧
      ∀ i j, ModRepEquiv (f i) (f j) → i = j } := by
    rintro ⟨f, _, hsurj, _⟩
    obtain ⟨i, _⟩ := hsurj trivRep htriv_mem
    exact Fin.elim0 i
  apply le_antisymm
  · exact Nat.sInf_le h1_in
  · by_contra hlt
    have hlt' : numBrauerIrr p P hP hpP B < 1 := Nat.lt_of_not_ge hlt
    have h0 : numBrauerIrr p P hP hpP B = 0 := Nat.lt_one_iff.mp hlt'
    have hmem0 := Nat.sInf_mem (⟨1, h1_in⟩ : { n : ℕ | _ }.Nonempty)
    rw [show numBrauerIrr p P hP hpP B = sInf _ from rfl] at h0
    rw [h0] at hmem0
    exact h0_notin hmem0

end MalleRobinsonConjecture
