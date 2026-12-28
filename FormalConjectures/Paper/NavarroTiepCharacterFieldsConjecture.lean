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
# The Navarro–Tiep Conjecture on Character Fields of $p'$-Degree Characters

Let $p$ be a prime and let $\chi$ be an irreducible complex character of a finite group $G$.
The field of values $\mathbb{Q}(\chi)$ is the smallest subfield of $\mathbb{C}$ containing every
value of $\chi$. Its conductor $c(\chi)$ is the least positive integer $n$ such that
$\mathbb{Q}(\chi)$ lies in the cyclotomic field $\mathbb{Q}_n = \mathbb{Q}(e^{2\pi i/n})$.

Navarro and Tiep (2021) classified the fields of values of irreducible characters of odd degree.
For an odd prime $p$, the analogous classification of fields of values of irreducible characters
of degree not divisible by $p$ is reduced to the following statement about quasi-simple groups.
Let $G$ be finite and quasi-simple, let $p$ be an odd prime, and let $\chi$ be an irreducible
character of $G$ with $p \nmid \chi(1)$. Write $c(\chi) = p^a m$ with $p \nmid m$. Then there
exists a $p$-element $g \in G$ such that
$$\mathbb{Q}(\chi(g)) \subseteq \mathbb{Q}_{p^a}
  \qquad\text{and}\qquad
  p \nmid [\mathbb{Q}_{p^a} : \mathbb{Q}(\chi(g))].$$
This is Conjecture B3 of Navarro–Tiep. If it holds, their Theorems B1 and B2 determine the
fields of values of $p'$-degree irreducible characters for every odd prime $p$.

The conjecture remains open. Albert (2026) proved it for several infinite families of
quasi-simple groups, including $\mathrm{PSL}_2(q)$, $\mathrm{PSL}_3(q)$, $\mathrm{PSU}_3(q)$,
$\mathrm{PSp}_4(q)$, $G_2(q)$, and ${}^3D_4(q)$. Hung, Navarro, and Tiep (2026) extended the
question to characters whose degrees are divisible by higher powers of $p$, and recorded that
Conjecture B3 itself is still unproved.

*References:*
- G. Navarro and P. H. Tiep, *The fields of values of characters of degree not divisible by
  $p$*, Forum Math. Pi **9** (2021), e2, Conjecture B3.
- M. Albert, *On a conjecture of Navarro and Tiep on character fields*, Comm. Algebra
  **54** (2026), 2516–2539; [arXiv:2501.08158](https://arxiv.org/abs/2501.08158).
- N. N. Hung, G. Navarro, and P. H. Tiep, *Primes and the field of values of characters*,
  [arXiv:2601.15987](https://arxiv.org/abs/2601.15987), 2026.
-/

@[expose] public section

open CategoryTheory

namespace NavarroTiepCharacterFieldsConjecture

/-- The cyclotomic field $\mathbb{Q}_n = \mathbb{Q}(e^{2\pi i/n})$, viewed inside $\mathbb{C}$. -/
noncomputable def cyclotomicSubfield (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / n)}

/-- The field of values $\mathbb{Q}(\chi)$ of the character of a finite-dimensional complex
representation. -/
noncomputable def characterField {G : Type*} [Group G] [Fintype G] (V : FDRep ℂ G) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range V.character)

/-- The conductor of $\chi$: the least positive integer $n$ with
$\mathbb{Q}(\chi) \subseteq \mathbb{Q}_n$. -/
noncomputable def characterConductor {G : Type*} [Group G] [Fintype G] (V : FDRep ℂ G) : ℕ :=
  sInf { n : ℕ | 0 < n ∧ characterField V ≤ cyclotomicSubfield n }

/-- A finite group is quasi-simple when it is perfect and simple modulo its centre. -/
def IsQuasisimple (G : Type*) [Group G] : Prop :=
  commutator G = ⊤ ∧ IsSimpleGroup (G ⧸ Subgroup.center G)

/-- A $p$-element is an element whose order is a power of $p$. -/
def IsPElement {G : Type*} [Group G] (p : ℕ) (g : G) : Prop :=
  ∃ k : ℕ, orderOf g = p ^ k

/-- The identity is a $p$-element for every $p$. -/
@[category test, AMS 20]
theorem isPElement_one {G : Type*} [Group G] (p : ℕ) : IsPElement p (1 : G) :=
  ⟨0, by simp [orderOf_one]⟩

/-- The first cyclotomic field is $\mathbb{Q}$. -/
@[category test, AMS 20]
theorem cyclotomicSubfield_one : cyclotomicSubfield 1 = ⊥ := by
  simp [cyclotomicSubfield, Complex.exp_two_pi_mul_I]

/-- The value $\chi(1)$ is the degree, hence lies in $\mathbb{Q}$. -/
@[category API, AMS 20]
theorem character_one_mem_bot {G : Type*} [Group G] [Fintype G] (V : FDRep ℂ G) :
    V.character 1 ∈ (⊥ : IntermediateField ℚ ℂ) := by
  rw [FDRep.char_one]
  exact natCast_mem _ _

/-- If the $p$-part of the conductor is trivial, then $g = 1$ witnesses the conclusion of
Conjecture B3: $\mathbb{Q}(\chi(1)) = \mathbb{Q} = \mathbb{Q}_1$ and the degree is $1$. -/
@[category test, AMS 20]
theorem navarro_tiep_a_zero {G : Type*} [Group G] [Fintype G] (p : ℕ) (hp : p.Prime)
    (V : FDRep ℂ G) (ha : (characterConductor V).factorization p = 0) :
    ∃ g : G, IsPElement p g ∧
      IntermediateField.adjoin ℚ {V.character g} ≤
        cyclotomicSubfield (p ^ (characterConductor V).factorization p) ∧
      ¬ p ∣ Module.finrank ℚ
          (cyclotomicSubfield (p ^ (characterConductor V).factorization p)) /
        Module.finrank ℚ (IntermediateField.adjoin ℚ {V.character g}) := by
  refine ⟨1, isPElement_one p, ?_, ?_⟩
  · rw [ha, pow_zero, cyclotomicSubfield_one, FDRep.char_one]
    exact IntermediateField.adjoin_simple_le_iff.mpr (natCast_mem _ _)
  · rw [ha, pow_zero, cyclotomicSubfield_one, FDRep.char_one]
    have hbot : IntermediateField.adjoin ℚ {(Module.finrank ℂ V : ℂ)} = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.mpr (natCast_mem _ _)
    rw [hbot]
    have h1 : Module.finrank ℚ (⊥ : IntermediateField ℚ ℂ) = 1 :=
      IntermediateField.finrank_eq_one_iff.mpr rfl
    rw [h1, Nat.div_self (by decide : 0 < 1)]
    exact hp.not_dvd_one

/-- No abelian group is quasi-simple: an abelian group is perfect only if it is trivial, and a
trivial group is not simple modulo its centre. -/
@[category test, AMS 20]
theorem not_isQuasisimple_of_commGroup (G : Type*) [CommGroup G] [Fintype G] :
    ¬ IsQuasisimple G := by
  intro h
  have hbot : commutator G = ⊥ := commutator_eq_bot G
  have htop : (⊤ : Subgroup G) = ⊥ := h.1.symm.trans hbot
  have hsub : Subsingleton G := by
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ (⊥ : Subgroup G) := by
      rw [← htop]
      exact Subgroup.mem_top x
    have hy : y ∈ (⊥ : Subgroup G) := by
      rw [← htop]
      exact Subgroup.mem_top y
    have hx1 : x = 1 := by simpa using hx
    have hy1 : y = 1 := by simpa using hy
    simp [hx1, hy1]
  have : Subsingleton (G ⧸ Subgroup.center G) :=
    ⟨fun x y => Quotient.inductionOn₂ x y fun a b => congrArg _ (Subsingleton.elim a b)⟩
  exact (not_nontrivial_iff_subsingleton.mpr this) h.2.toNontrivial

/-- **Navarro–Tiep Conjecture B3** (2021). Let $p$ be an odd prime and let $G$ be a finite
quasi-simple group. If $\chi$ is an irreducible complex character of $G$ whose degree is not
divisible by $p$, and if $c(\chi) = p^a m$ with $p \nmid m$, then some $p$-element $g \in G$
satisfies $\mathbb{Q}(\chi(g)) \subseteq \mathbb{Q}_{p^a}$ and
$p \nmid [\mathbb{Q}_{p^a} : \mathbb{Q}(\chi(g))]$. -/
@[category research open, AMS 20]
theorem navarro_tiep_character_fields_conjecture :
    ∀ (p : ℕ), p.Prime → p ≠ 2 →
      ∀ (G : Type) [Group G] [Fintype G], IsQuasisimple G →
        ∀ (V : FDRep ℂ G), Simple V → ¬ p ∣ Module.finrank ℂ V →
          ∃ g : G, IsPElement p g ∧
            IntermediateField.adjoin ℚ {V.character g} ≤
              cyclotomicSubfield (p ^ (characterConductor V).factorization p) ∧
            ¬ p ∣ Module.finrank ℚ
                (cyclotomicSubfield (p ^ (characterConductor V).factorization p)) /
              Module.finrank ℚ (IntermediateField.adjoin ℚ {V.character g}) := by
  sorry

end NavarroTiepCharacterFieldsConjecture
