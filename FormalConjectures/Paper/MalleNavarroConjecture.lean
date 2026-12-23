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
# The Malle–Navarro Conjecture on $p$-Block Invariants

Let $p$ be a prime and let $B$ be a $p$-block of a finite group $G$, with defect group $D$.
Write $k(B)$ for the number of ordinary irreducible characters in $B$, $k_0(B)$ for the number
of those characters of height zero, and $l(B)$ for the number of irreducible Brauer characters
in $B$. Malle and Navarro (2006) asked whether the inequalities
$$k(B) \le k_0(B)\, k(D') \qquad\text{and}\qquad k(B) \le l(B)\, k(D)$$
hold for every block, where $D' = [D,D]$ is the derived subgroup of $D$ and $k(H)$ is the
number of conjugacy classes of a finite group $H$. They proved the inequalities when $D$ is
normal in $G$, when $G$ is a symmetric group, and when $G$ is an exceptional group of Lie type
in defining characteristic.

When $D$ is abelian one has $k(D') = 1$, so the first inequality becomes $k(B) \le k_0(B)$.
Together with $k_0(B) \le k(B)$, this is the known direction of Brauer's height-zero conjecture.

Malle (2020) showed that, for $p \ge 5$, a block of a finite quasi-simple group is not a
minimal counterexample to either inequality. Brenner proved both inequalities for the
$2$-blocks and the unipotent $3$-blocks of $\mathrm{GL}_n(q)$ and $\mathrm{GU}_n(q)$ in
non-defining characteristic. The inequalities remain open for arbitrary finite groups.

Blocks and defect groups are recorded by Osima's idempotent criterion and Brauer's
defect-class characterization. The count $l(B)$ is the number of isomorphism classes of
simple modules of the block algebra $e_B\,\overline{\mathbb{F}}_p G$.

*References:*
- G. Malle and G. Navarro, *Inequalities for some blocks of finite groups*, Arch. Math.
  (Basel) **87** (2006), 390–399.
- G. Malle, *On the number of characters in blocks of quasi-simple groups*, Algebr.
  Represent. Theory **23** (2020), 513–539.
- S. Brenner, *On the Malle–Navarro conjecture for $2$- and $3$-blocks of general linear and
  unitary groups*, Comm. Algebra **49** (2021), 427–441.
- I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press, 1976, Ch. 15.
-/

@[expose] public section

open Polynomial

namespace MalleNavarroConjecture

/-- Conjugacy classes of a finite group form a finite type. -/
noncomputable instance {H : Type*} [Group H] [Fintype H] : Fintype (ConjClasses H) :=
  Fintype.ofFinite _

/-- Subgroups of a finite group are finite. -/
noncomputable instance {G : Type*} [Group G] [Fintype G] {H : Subgroup G} : Fintype H :=
  Fintype.ofFinite _

/-- Number of conjugacy classes of a finite group. -/
noncomputable def numConjClasses (H : Type*) [Group H] [Fintype H] : ℕ :=
  Fintype.card (ConjClasses H)

/-- Subring of algebraic integers inside $\mathbb{C}$. -/
def AlgIntRing : Subring ℂ := (integralClosure ℤ ℂ).toSubring

/-- Membership $z \in R_{\mathfrak{P}}$ in the localization of `AlgIntRing` at an ideal
$\mathfrak{P}$. -/
def InLocalRing (P : Ideal AlgIntRing) (z : ℂ) : Prop :=
  ∃ a b : AlgIntRing, b ∉ P ∧ z * (b : ℂ) = (a : ℂ)

/-- Membership $z \in \mathfrak{P} R_{\mathfrak{P}}$ in the maximal ideal of the localized ring. -/
def InLocalMaxIdeal (P : Ideal AlgIntRing) (z : ℂ) : Prop :=
  ∃ a b : AlgIntRing, a ∈ P ∧ b ∉ P ∧ z * (b : ℂ) = (a : ℂ)

/-- Predicate that $\chi : G \to \mathbb{C}$ is the character of a finite-dimensional irreducible
complex representation of $G$. -/
def IsIrrCharacter (G : Type*) [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)),
    Representation.IsIrreducible ρ ∧ χ = ρ.character

open scoped Classical in
/-- Group-algebra coefficient at $g \in G$ of the central idempotent
$e_B = \sum_{\chi \in B} e_\chi$. -/
noncomputable def blockIdempotentCoeff {G : Type*} [Group G] [Fintype G]
    (B : Finset (G → ℂ)) (g : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ χ ∈ B, χ 1 * χ g⁻¹

open scoped Classical in
/-- Central character value $\omega_\chi(\hat{x}) = |\operatorname{cl}_G(x)| \chi(x) / \chi(1)$. -/
noncomputable def centralCharVal {G : Type*} [Group G] [Fintype G]
    (χ : G → ℂ) (x : G) : ℂ :=
  ((Finset.univ.filter (fun g : G => IsConj x g)).card : ℂ) * χ x / χ 1

/-- Osima's characterization of a $p$-block $B \subseteq \operatorname{Irr}(G)$ relative to a
maximal ideal $\mathfrak{P}$ of `AlgIntRing` containing $p$. -/
def IsPBlock {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) : Prop :=
  p.Prime ∧ P.IsMaximal ∧ (p : AlgIntRing) ∈ P ∧ B.Nonempty ∧
    (∀ χ ∈ B, IsIrrCharacter G χ) ∧
    (∀ g : G, InLocalRing P (blockIdempotentCoeff B g)) ∧
    ∀ B' ⊂ B, B'.Nonempty → ∃ g : G, ¬ InLocalRing P (blockIdempotentCoeff B' g)

/-- Brauer's defect-class characterization of a defect subgroup $D \le G$ of a $p$-block $B$. -/
def IsDefectGroup {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G) : Prop :=
  IsPGroup p D ∧ ∃ x : G,
    ¬ InLocalMaxIdeal P (blockIdempotentCoeff B x) ∧
    (∃ χ ∈ B, ¬ InLocalMaxIdeal P (centralCharVal χ x)) ∧
    D ≤ Subgroup.centralizer {x} ∧
    ∀ Q : Subgroup G, IsPGroup p Q → D ≤ Q → Q ≤ Subgroup.centralizer {x} → Q = D

/-- An ordinary irreducible character $\chi$ has height zero in a block of defect group $D$ when
the $p$-part of $\chi(1)$ equals the $p$-part of $|G : D|$. -/
def IsHeightZero {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (D : Subgroup G) (χ : G → ℂ) : Prop :=
  ∃ n : ℕ, χ 1 = n ∧ n.factorization p =
    (Fintype.card G).factorization p - (Nat.card D).factorization p

open scoped Classical in
/-- The number $k_0(B)$ of height-zero ordinary irreducible characters in the block $B$. -/
noncomputable def numHeightZero {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (D : Subgroup G) (B : Finset (G → ℂ)) : ℕ :=
  (B.filter fun χ => IsHeightZero p D χ).card

/-- The modular coefficient field $\overline{\mathbb{F}}_p$. -/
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

/-- Every residue class of an algebraic integer is algebraic over $\mathbb{F}_p$. -/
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

/-- A chosen embedding of the residue field of $\mathfrak{P}$ into $\overline{\mathbb{F}}_p$. -/
noncomputable def residueHom (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P) :
    (AlgIntRing ⧸ P) →+* ModField p := by
  letI : Field (AlgIntRing ⧸ P) := Ideal.Quotient.field P
  letI : CharP (AlgIntRing ⧸ P) p := residue_charP p P hP hpP
  letI : Algebra (ZMod p) (AlgIntRing ⧸ P) := ZMod.algebra _ p
  letI : Algebra.IsAlgebraic (ZMod p) (AlgIntRing ⧸ P) :=
    ⟨residue_isAlgebraic p P⟩
  exact (IsAlgClosed.lift (R := ZMod p) (S := AlgIntRing ⧸ P) (M := ModField p)).toRingHom

/-- Reduction of a local-ring element to $\overline{\mathbb{F}}_p$. -/
noncomputable def reduceLocal (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P) (z : ℂ) : ModField p :=
  open scoped Classical in
  if h : InLocalRing P z then
    let a := Classical.choose h
    let b := Classical.choose (Classical.choose_spec h)
    residueHom p P hP hpP (Ideal.Quotient.mk P a) *
      (residueHom p P hP hpP (Ideal.Quotient.mk P b))⁻¹
  else 0

/-- The block idempotent $e_B$ in $\overline{\mathbb{F}}_p G$. -/
noncomputable def modularBlockIdempotent {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) : MonoidAlgebra (ModField p) G :=
  ∑ g : G, MonoidAlgebra.single g (reduceLocal p P hP hpP (blockIdempotentCoeff B g))

/-- A finite-dimensional representation of $G$ over $\overline{\mathbb{F}}_p$. -/
abbrev ModRep (p : ℕ) [Fact p.Prime] (G : Type*) [Monoid G] :=
  Σ d : ℕ, Representation (ModField p) G (Fin d → ModField p)

/-- Two modular representations are isomorphic when they have equal dimension and an
intertwining linear equivalence. -/
def ModRepEquiv {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (ρ σ : ModRep p G) : Prop :=
  ∃ _h : ρ.1 = σ.1,
    ∃ e : (Fin ρ.1 → ModField p) ≃ₗ[ModField p] (Fin σ.1 → ModField p),
      ∀ (g : G) (v : Fin ρ.1 → ModField p), e (ρ.2 g v) = σ.2 g (e v)

/-- The representation belongs to the block $B$ when it is irreducible and the modular block
idempotent acts as the identity. -/
def BelongsToBlock {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) (ρ : ModRep p G) : Prop :=
  Representation.IsIrreducible ρ.2 ∧
    ρ.2.asAlgebraHom (modularBlockIdempotent p P hP hpP B) = 1

/-- The number $l(B)$ of irreducible Brauer characters in the block $B$, counted as isomorphism
classes of simple modules of the block algebra. -/
noncomputable def numBrauerIrr {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) : ℕ :=
  sInf { n : ℕ | ∃ f : Fin n → ModRep p G,
    (∀ i, BelongsToBlock p P hP hpP B (f i)) ∧
    (∀ ρ, BelongsToBlock p P hP hpP B ρ → ∃ i, ModRepEquiv ρ (f i)) ∧
    ∀ i j, ModRepEquiv (f i) (f j) → i = j }

/-- For a finite abelian group, conjugacy classes are singletons. -/
@[category test, AMS 20]
theorem numConjClasses_commGroup (H : Type*) [CommGroup H] [Fintype H] :
    numConjClasses H = Fintype.card H := by
  have hinj : Function.Injective (ConjClasses.mk : H → ConjClasses H) := by
    intro a b h
    exact isConj_iff_eq.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have hsurj : Function.Surjective (ConjClasses.mk : H → ConjClasses H) := by
    intro c
    induction c using Quotient.inductionOn with
    | h a => exact ⟨a, rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)).symm

/-- The derived subgroup of a finite abelian group is trivial, so it has one conjugacy class. -/
@[category test, AMS 20]
theorem numConjClasses_commutator_abelian (D : Type*) [CommGroup D] [Fintype D] :
    numConjClasses (commutator D) = 1 := by
  have hbot : commutator D = ⊥ := commutator_eq_bot D
  have hsub : Subsingleton (commutator D) := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hx : (x : D) = 1 := by
      have : (x : D) ∈ (⊥ : Subgroup D) := by
        simpa [hbot] using x.property
      simpa using this
    have hy : (y : D) = 1 := by
      have : (y : D) ∈ (⊥ : Subgroup D) := by
        simpa [hbot] using y.property
      simpa using this
    simp [hx, hy]
  have huniq : ∀ c : ConjClasses (commutator D), c = ConjClasses.mk 1 := by
    intro c
    induction c using Quotient.inductionOn with
    | h a =>
      have : a = 1 := Subsingleton.elim a 1
      rw [this]
      rfl
  exact Fintype.card_eq_one_iff.mpr ⟨ConjClasses.mk 1, huniq⟩

/-- Every finite group has at least one conjugacy class. -/
@[category test, AMS 20]
theorem numConjClasses_pos (H : Type*) [Group H] [Fintype H] :
    0 < numConjClasses H :=
  Fintype.card_pos_iff.mpr ⟨ConjClasses.mk (1 : H)⟩

/-- A group of cardinality one has a single conjugacy class. -/
@[category API, AMS 20]
theorem numConjClasses_eq_one_of_card_eq_one (H : Type*) [Group H] [Fintype H]
    (h : Fintype.card H = 1) : numConjClasses H = 1 := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp h
  have huniq : ∀ c : ConjClasses H, c = ConjClasses.mk (1 : H) := by
    intro c
    induction c using Quotient.inductionOn with
    | h a =>
      have : a = (1 : H) := (hx a).trans (hx 1).symm
      rw [this]
      rfl
  exact Fintype.card_eq_one_iff.mpr ⟨ConjClasses.mk (1 : H), huniq⟩

/-- If the defect group is trivial, then $k(D) = k(D') = 1$. Consequently both Malle–Navarro
inequalities hold as soon as the defect-zero block invariants satisfy
$k(B) = k_0(B) = l(B) = 1$. -/
@[category test, AMS 20]
theorem malle_navarro_defect_zero {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) (D : Subgroup G)
    (hcard : Fintype.card D = 1)
    (hk : B.card = 1) (hk0 : numHeightZero p D B = 1)
    (hl : numBrauerIrr p P hP hpP B = 1) :
    B.card ≤ numHeightZero p D B * numConjClasses (commutator D) ∧
      B.card ≤ numBrauerIrr p P hP hpP B * numConjClasses D := by
  have hD : numConjClasses D = 1 := numConjClasses_eq_one_of_card_eq_one D hcard
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hcard
  have hsub : Subsingleton D := ⟨fun a b => (hx a).trans (hx b).symm⟩
  have hcomm : Fintype.card (commutator D) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨1, fun y => Subtype.ext (Subsingleton.elim _ _)⟩
  have hD' : numConjClasses (commutator D) = 1 :=
    numConjClasses_eq_one_of_card_eq_one (commutator D) hcomm
  constructor
  · simp [hk, hk0, hD']
  · simp [hk, hl, hD]

/-- **Malle–Navarro height-zero inequality** (2006): for a $p$-block $B$ with defect group $D$,
$k(B) \le k_0(B)\, k(D')$, where $D' = [D,D]$. -/
@[category research open, AMS 20]
theorem malle_navarro_height_zero_conjecture {G : Type} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G)
    (hB : IsPBlock p P B) (hD : IsDefectGroup p P B D) :
    B.card ≤ numHeightZero p D B * numConjClasses (commutator D) := by
  sorry

/-- **Malle–Navarro Brauer inequality** (2006): for a $p$-block $B$ with defect group $D$,
$k(B) \le l(B)\, k(D)$. -/
@[category research open, AMS 20]
theorem malle_navarro_brauer_conjecture {G : Type} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) (D : Subgroup G)
    (hB : IsPBlock p P B) (hD : IsDefectGroup p P B D) :
    B.card ≤ numBrauerIrr p P hP hpP B * numConjClasses D := by
  sorry

end MalleNavarroConjecture
