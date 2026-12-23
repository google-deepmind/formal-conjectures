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

/-- A section $K/N$ of $D$ is elementary abelian of order $p^r$ when $N \trianglelefteq K \le D$,
$K/N$ is commutative of exponent dividing $p$, and $|K/N| = p^r$. -/
def HasElementaryAbelianSection (p : ℕ) (D : Type*) [Group D] (r : ℕ) : Prop :=
  ∃ (K : Subgroup D) (N : Subgroup K) (_ : N.Normal),
    (∀ x y : K ⧸ N, x * y = y * x) ∧ (∀ x : K ⧸ N, x ^ p = 1) ∧ Nat.card (K ⧸ N) = p ^ r

/-- The sectional $p$-rank of a finite group: the largest $r$ for which the group has an
elementary abelian section of order $p^r$. The bound $r \le |D|$ keeps the supremum finite. -/
noncomputable def sectionalPRank (p : ℕ) (D : Type*) [Group D] [Fintype D] : ℕ :=
  sSup { r : ℕ | r ≤ Nat.card D ∧ HasElementaryAbelianSection p D r }

/-- Subring of algebraic integers inside $\mathbb{C}$. -/
def AlgIntRing : Subring ℂ := (integralClosure ℤ ℂ).toSubring

/-- Membership in the localization of `AlgIntRing` at an ideal. -/
def InLocalRing (P : Ideal AlgIntRing) (z : ℂ) : Prop :=
  ∃ a b : AlgIntRing, b ∉ P ∧ z * (b : ℂ) = (a : ℂ)

/-- Membership in the maximal ideal of the localized ring. -/
def InLocalMaxIdeal (P : Ideal AlgIntRing) (z : ℂ) : Prop :=
  ∃ a b : AlgIntRing, a ∈ P ∧ b ∉ P ∧ z * (b : ℂ) = (a : ℂ)

/-- The character of a finite-dimensional irreducible complex representation. -/
def IsIrrCharacter (G : Type*) [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)),
    Representation.IsIrreducible ρ ∧ χ = ρ.character

open scoped Classical in
/-- Coefficient of the central block idempotent. -/
noncomputable def blockIdempotentCoeff {G : Type*} [Group G] [Fintype G]
    (B : Finset (G → ℂ)) (g : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ χ ∈ B, χ 1 * χ g⁻¹

open scoped Classical in
/-- Central character value on a conjugacy class. -/
noncomputable def centralCharVal {G : Type*} [Group G] [Fintype G]
    (χ : G → ℂ) (x : G) : ℂ :=
  ((Finset.univ.filter (fun g : G => IsConj x g)).card : ℂ) * χ x / χ 1

/-- Osima's characterization of a $p$-block. -/
def IsPBlock {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) : Prop :=
  p.Prime ∧ P.IsMaximal ∧ (p : AlgIntRing) ∈ P ∧ B.Nonempty ∧
    (∀ χ ∈ B, IsIrrCharacter G χ) ∧
    (∀ g : G, InLocalRing P (blockIdempotentCoeff B g)) ∧
    ∀ B' ⊂ B, B'.Nonempty → ∃ g : G, ¬ InLocalRing P (blockIdempotentCoeff B' g)

/-- Brauer's defect-class characterization of a defect group. -/
def IsDefectGroup {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G) : Prop :=
  IsPGroup p D ∧ ∃ x : G,
    ¬ InLocalMaxIdeal P (blockIdempotentCoeff B x) ∧
    (∃ χ ∈ B, ¬ InLocalMaxIdeal P (centralCharVal χ x)) ∧
    D ≤ Subgroup.centralizer {x} ∧
    ∀ Q : Subgroup G, IsPGroup p Q → D ≤ Q → Q ≤ Subgroup.centralizer {x} → Q = D

/-- An algebraic closure of $\mathbb{F}_p$. -/
abbrev ModField (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

/-- The residue field of a maximal ideal containing $p$ has characteristic $p$. -/
@[category API, AMS 20]
lemma residue_charP (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P) :
    CharP (AlgIntRing ⧸ P) p := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro hn
    have hnP : (n : AlgIntRing) ∈ P := by
      simpa using (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp hn
    by_cases hdiv : p ∣ n
    · exact hdiv
    · have hcop : Nat.Coprime n p := ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hdiv).symm
      obtain ⟨a, b, hab⟩ := hcop.isCoprime
      have h1 : (1 : AlgIntRing) ∈ P := by
        have : (a : AlgIntRing) * n + (b : AlgIntRing) * p = 1 := by
          exact_mod_cast hab
        rw [← this]
        exact P.add_mem (P.mul_mem_left _ hnP) (P.mul_mem_left _ hpP)
      exact (hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)).elim
  · intro hdiv
    obtain ⟨k, rfl⟩ := hdiv
    have hp0 : ((p : ℕ) : AlgIntRing ⧸ P) = 0 := by
      simpa using (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr hpP
    simp [hp0]

/-- Residue classes of algebraic integers are algebraic over $\mathbb{F}_p$. -/
@[category API, AMS 20]
lemma residue_isAlgebraic (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    [CharP (AlgIntRing ⧸ P) p] (x : AlgIntRing ⧸ P) :
    let : Algebra (ZMod p) (AlgIntRing ⧸ P) := ZMod.algebra _ p
    IsAlgebraic (ZMod p) x := by
  let : Algebra (ZMod p) (AlgIntRing ⧸ P) := ZMod.algebra _ p
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : IsIntegral ℤ (a : ℂ) := a.property
  obtain ⟨f, hfmon, hfeval⟩ := ha
  refine ⟨f.map (Int.castRingHom (ZMod p)), (hfmon.map _).ne_zero, ?_⟩
  have hC : eval₂ (algebraMap ℤ ℂ) (a : ℂ) f = 0 := hfeval
  have hcompC : (algebraMap AlgIntRing ℂ).comp (algebraMap ℤ AlgIntRing) = algebraMap ℤ ℂ := by
    ext n; simp
  have hA : eval₂ (algebraMap ℤ AlgIntRing) a f = 0 := by
    apply Subtype.val_injective
    change (algebraMap AlgIntRing ℂ) (eval₂ (algebraMap ℤ AlgIntRing) a f) =
      (algebraMap AlgIntRing ℂ) 0
    rw [map_zero, ← hC, ← hcompC]
    exact hom_eval₂ f (algebraMap ℤ AlgIntRing) (algebraMap AlgIntRing ℂ) a
  have hcompQ : (Ideal.Quotient.mk P).comp (algebraMap ℤ AlgIntRing) =
      algebraMap ℤ (AlgIntRing ⧸ P) := by
    ext n; simp
  have hQ : eval₂ (algebraMap ℤ (AlgIntRing ⧸ P)) (Ideal.Quotient.mk P a) f = 0 := by
    rw [← hcompQ, ← hom_eval₂, hA, map_zero]
  have hmap : aeval (Ideal.Quotient.mk P a) (f.map (Int.castRingHom (ZMod p))) =
      eval₂ (algebraMap ℤ (AlgIntRing ⧸ P)) (Ideal.Quotient.mk P a) f := by
    rw [aeval_def, eval₂_map]
    congr 1
    ext n
    simp [algebraMap]
  rw [hmap, hQ]

/-- A chosen embedding of the residue field into an algebraic closure of $\mathbb{F}_p$. -/
noncomputable def residueHom (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P) :
    (AlgIntRing ⧸ P) →+* ModField p := by
  letI : Field (AlgIntRing ⧸ P) := Ideal.Quotient.field P
  letI : CharP (AlgIntRing ⧸ P) p := residue_charP p P hP hpP
  letI : Algebra (ZMod p) (AlgIntRing ⧸ P) := ZMod.algebra _ p
  letI : Algebra.IsAlgebraic (ZMod p) (AlgIntRing ⧸ P) :=
    ⟨residue_isAlgebraic p P⟩
  exact (IsAlgClosed.lift (R := ZMod p) (S := AlgIntRing ⧸ P) (M := ModField p)).toRingHom

/-- Reduction of a local-ring element to characteristic $p$. -/
noncomputable def reduceLocal (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P) (z : ℂ) : ModField p :=
  open scoped Classical in
  if h : InLocalRing P z then
    let a := Classical.choose h
    let b := Classical.choose (Classical.choose_spec h)
    residueHom p P hP hpP (Ideal.Quotient.mk P a) *
      (residueHom p P hP hpP (Ideal.Quotient.mk P b))⁻¹
  else 0

/-- The block idempotent in characteristic $p$. -/
noncomputable def modularBlockIdempotent {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) : MonoidAlgebra (ModField p) G :=
  ∑ g : G, MonoidAlgebra.single g (reduceLocal p P hP hpP (blockIdempotentCoeff B g))

/-- A finite-dimensional representation over an algebraic closure of $\mathbb{F}_p$. -/
abbrev ModRep (p : ℕ) [Fact p.Prime] (G : Type*) [Monoid G] :=
  Σ d : ℕ, Representation (ModField p) G (Fin d → ModField p)

/-- Isomorphism of modular representations. -/
def ModRepEquiv {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (ρ σ : ModRep p G) : Prop :=
  ∃ _h : ρ.1 = σ.1,
    ∃ e : (Fin ρ.1 → ModField p) ≃ₗ[ModField p] (Fin σ.1 → ModField p),
      ∀ (g : G) (v : Fin ρ.1 → ModField p), e (ρ.2 g v) = σ.2 g (e v)

/-- A simple modular representation belonging to the block. -/
def BelongsToBlock {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) (ρ : ModRep p G) : Prop :=
  Representation.IsIrreducible ρ.2 ∧
    ρ.2.asAlgebraHom (modularBlockIdempotent p P hP hpP B) = 1

/-- The number $\ell(B)$ of irreducible Brauer characters in the block. -/
noncomputable def numBrauerIrr {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) : ℕ :=
  sInf { n : ℕ | ∃ f : Fin n → ModRep p G,
    (∀ i, BelongsToBlock p P hP hpP B (f i)) ∧
    (∀ ρ, BelongsToBlock p P hP hpP B ρ → ∃ i, ModRepEquiv ρ (f i)) ∧
    ∀ i j, ModRepEquiv (f i) (f j) → i = j }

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

end MalleRobinsonConjecture
