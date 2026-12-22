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
# Alperin's weight conjecture

Let $G$ be a finite group and $p$ a prime. A *$p$-weight* of $G$ is a pair $(Q, \psi)$ where
$Q \le G$ is a $p$-subgroup and $\psi$ is an irreducible complex character of defect zero of the
quotient $N_G(Q)/Q$, that is, $p$ does not divide $|N_G(Q)/Q| / \psi(1)$. The group $G$ acts on
the set of $p$-weights by conjugation, and the $G$-orbits are the *conjugacy classes of
$p$-weights*.

Alperin's weight conjecture (1987) asserts that the number of conjugacy classes of $p$-weights of
$G$ equals the number $\ell(G)$ of isomorphism classes of simple modules of $kG$, where $k$ is an
algebraically closed field of characteristic $p$. By a classical theorem of Brauer, $\ell(G)$
equals the number of conjugacy classes of $p$-regular elements of $G$ (elements whose order is not
divisible by $p$), which is the form used here.

The conjecture is known for several families of groups, for instance symmetric groups and groups
of Lie type in defining characteristic, and it is implied by the Alperin–McKay–Navarro conjecture.

*References:*
- [Wikipedia, Alperin's weight conjecture](https://en.wikipedia.org/wiki/Alperin%27s_weight_conjecture)
- J. L. Alperin, *Weights for finite groups*, Proc. Sympos. Pure Math. **47** (1987), 369–379.
-/

@[expose] public section

namespace AlperinWeightConjecture

/-- Predicate that $\chi : H \to \mathbb{C}$ is the character of a finite-dimensional irreducible
complex representation of $H$. -/
def IsIrrCharacter (H : Type*) [Group H] (χ : H → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : Representation ℂ H (Fin d → ℂ)),
    Representation.IsIrreducible ρ ∧ χ = ρ.character

/-- The degree $\chi(1)$ of a complex character, extracted as a natural number via
`Nat.floor (χ 1).re`. -/
noncomputable def charDeg {H : Type*} [Group H] (χ : H → ℂ) : ℕ :=
  Nat.floor (χ 1).re

/-- The quotient $N_G(Q) / Q$ of the normalizer of $Q$ by $Q$. -/
abbrev normalizerQuotient {G : Type*} [Group G] (Q : Subgroup G) : Type _ :=
  Subgroup.normalizer (Q : Set G) ⧸ Q.subgroupOf (Subgroup.normalizer (Q : Set G))

/-- The function $N_G(Q) \to \mathbb{C}$ obtained by pulling a function on $N_G(Q)/Q$ back along
the quotient map. -/
def liftQuot {G : Type*} [Group G] (Q : Subgroup G) (ψ : normalizerQuotient Q → ℂ) :
    Subgroup.normalizer (Q : Set G) → ℂ :=
  fun n => ψ (QuotientGroup.mk n)

/-- A $p$-weight of $G$: a $p$-subgroup $Q \le G$ together with a function $\chi$ on the normalizer
$N_G(Q)$ that is the pullback of an irreducible character of defect zero of $N_G(Q)/Q$. -/
structure Weight (p : ℕ) (G : Type*) [Group G] [Fintype G] where
  /-- The $p$-subgroup $Q$. -/
  Q : Subgroup G
  /-- The pullback to $N_G(Q)$ of the character $\psi$ of $N_G(Q) / Q$. -/
  χ : Subgroup.normalizer (Q : Set G) → ℂ
  isPGroup : IsPGroup p Q
  isIrr : ∃ ψ : normalizerQuotient Q → ℂ, IsIrrCharacter (normalizerQuotient Q) ψ ∧
    χ = liftQuot Q ψ ∧ ¬ p ∣ Nat.card (normalizerQuotient Q) / charDeg ψ

/-- An element $g \in G$ is *$p$-regular* if $p$ does not divide its order. -/
def IsPRegular (p : ℕ) {G : Type*} [Group G] (g : G) : Prop :=
  ¬ p ∣ orderOf g

/-- The conjugate $gQg^{-1}$ of a subgroup $Q \le G$. -/
def conjSubgroup {G : Type*} [Group G] (g : G) (Q : Subgroup G) : Subgroup G :=
  Q.map (MulAut.conj g).toMonoidHom

@[category API, AMS 20]
lemma mem_conjSubgroup_iff {G : Type*} [Group G] (g : G) (Q : Subgroup G) (x : G) :
    x ∈ conjSubgroup g Q ↔ g⁻¹ * x * g ∈ Q := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro hx
    exact ⟨g⁻¹ * x * g, hx, by simp [MulAut.conj_apply, mul_assoc]⟩

@[category API, AMS 20]
lemma conj_mem_normalizer_iff {G : Type*} [Group G] (g : G) (Q : Subgroup G) (n : G) :
    g * n * g⁻¹ ∈ Subgroup.normalizer (conjSubgroup g Q : Set G) ↔
      n ∈ Subgroup.normalizer (Q : Set G) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h x
    have hx := h (g * x * g⁻¹)
    simp only [mem_conjSubgroup_iff] at hx
    simpa [mul_assoc] using hx
  · intro h x
    have hx := h (g⁻¹ * x * g)
    simp only [mem_conjSubgroup_iff]
    simpa [mul_assoc] using hx

@[category API, AMS 20]
lemma conj_mem_normalizer {G : Type*} [Group G] (g : G) (Q : Subgroup G)
    (n : Subgroup.normalizer (Q : Set G)) :
    g * n * g⁻¹ ∈ Subgroup.normalizer (conjSubgroup g Q : Set G) :=
  (conj_mem_normalizer_iff g Q n).2 n.2

/-- The $p$-weight $w'$ is *conjugate* to the $p$-weight $w$ if some $g \in G$ carries $w.Q$ to
$w'.Q$ and $w.\chi$ to $w'.\chi$. -/
def Weight.IsConjugate {p : ℕ} {G : Type*} [Group G] [Fintype G] (w w' : Weight p G) : Prop :=
  ∃ g : G, ∃ h : w'.Q = conjSubgroup g w.Q,
    ∀ n : Subgroup.normalizer (w.Q : Set G),
      w'.χ ⟨g * n * g⁻¹, by rw [h]; exact conj_mem_normalizer g w.Q n⟩ = w.χ n

@[category API, AMS 20]
lemma conjSubgroup_one {G : Type*} [Group G] (Q : Subgroup G) : conjSubgroup 1 Q = Q := by
  ext x; simp [mem_conjSubgroup_iff]

@[category API, AMS 20]
lemma conjSubgroup_mul {G : Type*} [Group G] (g h : G) (Q : Subgroup G) :
    conjSubgroup (g * h) Q = conjSubgroup g (conjSubgroup h Q) := by
  ext x
  simp only [mem_conjSubgroup_iff, mul_inv_rev, mul_assoc]

@[category API, AMS 20]
lemma conjSubgroup_inv {G : Type*} [Group G] (g : G) (Q : Subgroup G) :
    conjSubgroup g⁻¹ (conjSubgroup g Q) = Q := by
  rw [← conjSubgroup_mul, inv_mul_cancel, conjSubgroup_one]

@[category API, AMS 20]
lemma weight_isConjugate_refl {p : ℕ} {G : Type*} [Group G] [Fintype G] (w : Weight p G) :
    w.IsConjugate w := by
  refine ⟨1, conjSubgroup_one w.Q |>.symm, fun n => ?_⟩
  congr 1
  ext
  simp

@[category API, AMS 20]
lemma conj_mem_normalizer_gen {G : Type*} [Group G] (g : G) {Q R : Subgroup G}
    (h : R = conjSubgroup g Q) (n : Subgroup.normalizer (Q : Set G)) :
    g * n * g⁻¹ ∈ Subgroup.normalizer (R : Set G) := by
  rw [h]; exact conj_mem_normalizer g Q n

@[category API, AMS 20]
lemma weight_isConjugate_symm {p : ℕ} {G : Type*} [Group G] [Fintype G] {w w' : Weight p G}
    (hw : w.IsConjugate w') : w'.IsConjugate w := by
  obtain ⟨g, h, hχ⟩ := hw
  have hQ : w.Q = conjSubgroup g⁻¹ w'.Q := by rw [h, conjSubgroup_inv]
  refine ⟨g⁻¹, hQ, fun n' => ?_⟩
  have hn : g⁻¹ * (n' : G) * g⁻¹⁻¹ ∈ Subgroup.normalizer (w.Q : Set G) := by
    rw [hQ]; exact conj_mem_normalizer g⁻¹ w'.Q n'
  have := hχ ⟨g⁻¹ * n' * g⁻¹⁻¹, hn⟩
  rw [← this]
  congr 1
  apply Subtype.ext
  simp only
  group

@[category API, AMS 20]
lemma weight_isConjugate_trans {p : ℕ} {G : Type*} [Group G] [Fintype G] {w w' w'' : Weight p G}
    (h1 : w.IsConjugate w') (h2 : w'.IsConjugate w'') : w.IsConjugate w'' := by
  obtain ⟨g, hg, hχg⟩ := h1
  obtain ⟨k, hk, hχk⟩ := h2
  refine ⟨k * g, by rw [hk, hg, conjSubgroup_mul], fun n => ?_⟩
  have hm : g * (n : G) * g⁻¹ ∈ Subgroup.normalizer (w'.Q : Set G) :=
    conj_mem_normalizer_gen g hg n
  have e1 := hχg n
  have e2 := hχk ⟨g * n * g⁻¹, hm⟩
  rw [← e1, ← e2]
  congr 1
  ext
  simp [mul_assoc]

/-- Conjugacy of $p$-weights, as a setoid. -/
def weightSetoid (p : ℕ) (G : Type*) [Group G] [Fintype G] : Setoid (Weight p G) where
  r := Weight.IsConjugate
  iseqv := ⟨weight_isConjugate_refl, weight_isConjugate_symm, weight_isConjugate_trans⟩

/-- The number of conjugacy classes of $p$-weights of $G$. -/
noncomputable def numWeightClasses (p : ℕ) (G : Type*) [Group G] [Fintype G] : ℕ :=
  Nat.card (Quotient (weightSetoid p G))

/-- Conjugacy of $p$-regular elements, as a setoid. -/
def pRegularSetoid (p : ℕ) (G : Type*) [Group G] : Setoid {g : G // IsPRegular p g} where
  r x y := IsConj (x : G) y
  iseqv := ⟨fun _ => IsConj.refl _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The number of conjugacy classes of $p$-regular elements of $G$. By Brauer's theorem this is
the number of simple $kG$-modules for an algebraically closed field $k$ of characteristic $p$. -/
noncomputable def numPRegularClasses (p : ℕ) (G : Type*) [Group G] : ℕ :=
  Nat.card (Quotient (pRegularSetoid p G))

/-
### Sanity checks
-/

/-- Sanity check: the trivial group has a single $p$-regular conjugacy class. -/
@[category test, AMS 20]
theorem numPRegularClasses_punit (p : ℕ) (hp : p ≠ 1) : numPRegularClasses p PUnit = 1 := by
  unfold numPRegularClasses
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · refine ⟨fun a b => ?_⟩
    revert a b
    refine Quotient.ind fun a => Quotient.ind fun b => ?_
    apply Quotient.sound
    have hab : a = b := Subtype.ext (Subsingleton.elim _ _)
    rw [hab]
  · exact ⟨Quotient.mk _ ⟨1, fun h => hp (Nat.dvd_one.mp (orderOf_one (G := PUnit) ▸ h))⟩⟩

/-- Sanity check: the degree of the trivial character is $1$. -/
@[category test, AMS 20]
theorem charDeg_one (H : Type*) [Group H] : charDeg (fun _ : H => (1 : ℂ)) = 1 := by
  simp [charDeg]

/-- Sanity check: the one-dimensional trivial representation gives an irreducible character. -/
@[category test, AMS 20]
theorem isIrrCharacter_one (H : Type*) [Group H] :
    IsIrrCharacter H (fun _ : H => (1 : ℂ)) := by
  refine ⟨1, Representation.trivial ℂ H (Fin 1 → ℂ), ?_, ?_⟩
  · show IsSimpleOrder (Subrepresentation (Representation.trivial ℂ H (Fin 1 → ℂ)))
    have hnt : (⊥ : Subrepresentation (Representation.trivial ℂ H (Fin 1 → ℂ))) ≠ ⊤ := by
      intro h
      have h1 : (fun _ : Fin 1 => (1 : ℂ)) ∈ (⊤ : Subrepresentation
          (Representation.trivial ℂ H (Fin 1 → ℂ))).toSubmodule := Submodule.mem_top
      rw [← h] at h1
      have h2 : (fun _ : Fin 1 => (1 : ℂ)) = 0 := h1
      have := congrFun h2 0
      simp at this
    have : Nontrivial (Subrepresentation (Representation.trivial ℂ H (Fin 1 → ℂ))) :=
      ⟨⊥, ⊤, hnt⟩
    rw [isSimpleOrder_iff]
    refine ⟨inferInstance, fun W => ?_⟩
    by_cases hbot : W.toSubmodule = ⊥
    · left
      exact Subrepresentation.toSubmodule_injective hbot
    · right
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W.toSubmodule).1 hbot
      have hvx : v 0 ≠ 0 := by
        intro h0
        apply hv0
        ext i
        fin_cases i
        exact h0
      apply Subrepresentation.toSubmodule_injective
      show W.toSubmodule = ⊤
      rw [eq_top_iff]
      intro x _
      have hx : x = (x 0 / v 0) • v := by
        ext i
        fin_cases i
        simp [hvx]
      rw [hx]
      exact W.toSubmodule.smul_mem _ hv
  · ext h
    simp [Representation.character, Representation.trivial]

/-- Sanity check: conjugating a subgroup by $g$ and then by $g^{-1}$ gives it back. -/
@[category test, AMS 20]
theorem conjSubgroup_conjSubgroup_inv {G : Type*} [Group G] (g : G) (Q : Subgroup G) :
    conjSubgroup g⁻¹ (conjSubgroup g Q) = Q :=
  conjSubgroup_inv g Q

/-- Sanity check: every $p$-weight is conjugate to itself. -/
@[category test, AMS 20]
theorem isConjugate_self {p : ℕ} {G : Type*} [Group G] [Fintype G] (w : Weight p G) :
    w.IsConjugate w :=
  weight_isConjugate_refl w

/--
**Alperin's weight conjecture** (1987).
For every finite group $G$ and every prime $p$, the number of conjugacy classes of $p$-weights of
$G$ equals the number of conjugacy classes of $p$-regular elements of $G$.
-/
@[category research open, AMS 20]
theorem alperin_weight_conjecture (G : Type*) [Group G] [Fintype G] (p : ℕ) (hp : p.Prime) :
    numWeightClasses p G = numPRegularClasses p G := by
  sorry

end AlperinWeightConjecture
