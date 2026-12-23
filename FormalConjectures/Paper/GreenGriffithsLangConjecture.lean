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
# The Green–Griffiths–Lang conjecture

Let $X$ be a smooth complex projective variety of general type, so that its Kodaira dimension
equals $\dim X$. An entire curve in $X$ is a holomorphic map $\mathbb{C} \to X$.

The weak Green–Griffiths conjecture asserts that every nonconstant entire curve is algebraically
degenerate: its image lies in a proper Zariski-closed subset, which may depend on the curve.
The strong Green–Griffiths–Lang conjecture asserts that one proper Zariski-closed subset contains
the image of every nonconstant entire curve.

The conjecture holds for curves of genus at least $2$, by Picard's theorem. For surfaces of
general type there are partial results of Bogomolov, McQuillan, Paun, and Demailly. A December
2026 preprint of Guo, Hou, and Xie claims the surface case; the authors note that the argument
awaits complete human review. In dimension at least $3$ the conjecture remains open in general.

*References:*
- [GG80] M. Green and P. Griffiths, *Two applications of algebraic geometry to entire holomorphic
  mappings*, The Chern Symposium 1979, Springer, 1980, 41–74.
- [La86] S. Lang, *Hyperbolic and Diophantine analysis*, Bull. Amer. Math. Soc. **14** (1986),
  159–205.
- [McQ98] M. McQuillan, *Diophantine approximations and foliations*, Publ. Math. IHÉS **87**
  (1998), 121–174.
- [De12] J.-P. Demailly, *Hyperbolic algebraic varieties and holomorphic differential equations*,
  Acta Math. Vietnam. **37** (2012), 441–512.
- [GHX26] B. Guo, L. Hou and S.-Y. Xie, *Entire curves on surfaces of general type*, 2026.
  arXiv:2612.24584.
-/

@[expose] public section

namespace GreenGriffithsLangConjecture

/-- Data of a smooth complex projective variety, with its Zariski-closed subsets and entire
curves. -/
structure ComplexProjectiveVarietyData where
  /-- The underlying point set. -/
  Carrier : Type
  /-- The complex dimension. -/
  dim : ℕ
  /-- The Kodaira dimension, with `⊥` standing for $-\infty$. -/
  kodairaDim : WithBot ℕ
  kodairaDim_le_dim : kodairaDim ≤ dim
  /-- The Zariski-closed subsets. -/
  IsZariskiClosed : Set Carrier → Prop
  closed_empty : IsZariskiClosed ∅
  closed_univ : IsZariskiClosed Set.univ
  closed_union : ∀ s t, IsZariskiClosed s → IsZariskiClosed t → IsZariskiClosed (s ∪ t)
  closed_finite_union : ∀ S : Finset (Set Carrier),
    (∀ s ∈ S, IsZariskiClosed s) → IsZariskiClosed (⋃ s ∈ S, s)
  closed_sInter : ∀ S : Set (Set Carrier),
    (∀ s ∈ S, IsZariskiClosed s) → IsZariskiClosed (⋂₀ S)
  closed_singleton : ∀ x, IsZariskiClosed {x}
  /-- The entire holomorphic curves $\mathbb{C} \to X$. -/
  IsEntireCurve : (ℂ → Carrier) → Prop
  entire_const : ∀ x, IsEntireCurve fun _ => x
  entire_precomp : ∀ f, IsEntireCurve f → ∀ g : ℂ → ℂ,
    Differentiable ℂ g → IsEntireCurve (f ∘ g)

/-- A variety is of general type when its Kodaira dimension equals its dimension. -/
def IsOfGeneralType (X : ComplexProjectiveVarietyData) : Prop :=
  X.kodairaDim = (X.dim : WithBot ℕ)

/-- A variety is Brody hyperbolic when every entire curve is constant. -/
def IsBrodyHyperbolic (X : ComplexProjectiveVarietyData) : Prop :=
  ∀ f, X.IsEntireCurve f → ∀ z₁ z₂, f z₁ = f z₂

/-- The strong Green–Griffiths–Lang condition: one proper Zariski-closed set contains every
nonconstant entire curve. -/
def SatisfiesStrongGGL (X : ComplexProjectiveVarietyData) : Prop :=
  ∃ Z : Set X.Carrier, X.IsZariskiClosed Z ∧ Z ≠ Set.univ ∧
    ∀ f, X.IsEntireCurve f → ¬ (∀ z₁ z₂, f z₁ = f z₂) → Set.range f ⊆ Z

/-- The weak Green–Griffiths condition: each nonconstant entire curve is algebraically
degenerate. -/
def SatisfiesWeakGGL (X : ComplexProjectiveVarietyData) : Prop :=
  ∀ f, X.IsEntireCurve f → ¬ (∀ z₁ z₂, f z₁ = f z₂) →
    ∃ Z : Set X.Carrier, X.IsZariskiClosed Z ∧ Z ≠ Set.univ ∧ Set.range f ⊆ Z

/-- The strong conjecture implies the weak conjecture. -/
@[category test, AMS 14 32]
theorem strongGGL_implies_weakGGL (X : ComplexProjectiveVarietyData)
    (h : SatisfiesStrongGGL X) : SatisfiesWeakGGL X := by
  obtain ⟨Z, hZ, hproper, hcontain⟩ := h
  intro f hf hnonconst
  exact ⟨Z, hZ, hproper, hcontain f hf hnonconst⟩

/-- A nonempty Brody hyperbolic variety satisfies the strong condition, with empty exceptional
locus. -/
@[category test, AMS 14 32]
theorem brodyHyperbolic_implies_strongGGL (X : ComplexProjectiveVarietyData)
    [Nonempty X.Carrier] (h : IsBrodyHyperbolic X) : SatisfiesStrongGGL X := by
  refine ⟨∅, X.closed_empty, ?_, ?_⟩
  · intro hempty
    obtain ⟨x⟩ := ‹Nonempty X.Carrier›
    have : x ∈ (∅ : Set X.Carrier) := by simp [hempty]
    exact this
  · intro f hf hnonconst
    exact (hnonconst (h f hf)).elim

/-- The image of a constant curve is a singleton, hence a proper Zariski-closed subset whenever
the variety has at least two points. -/
@[category test, AMS 14 32]
theorem constant_curve_is_algebraically_degenerate (X : ComplexProjectiveVarietyData)
    [Nontrivial X.Carrier] (x : X.Carrier) :
    X.IsEntireCurve (fun _ => x) ∧
      X.IsZariskiClosed (Set.range fun _ : ℂ => x) ∧
      Set.range (fun _ : ℂ => x) ≠ Set.univ ∧
      Set.range (fun _ : ℂ => x) = {x} := by
  refine ⟨X.entire_const x, ?_, ?_, Set.range_const⟩
  · simpa [Set.range_const] using X.closed_singleton x
  · intro h
    obtain ⟨y, hy⟩ := exists_ne x
    have : y ∈ Set.range fun _ : ℂ => x := by simp [h]
    exact hy (by simpa [Set.range_const] using this)

/-- Under the weak conjecture, a nonconstant entire curve cannot be surjective. -/
@[category test, AMS 14 32]
theorem no_nonconstant_curve_surjective_of_weakGGL (X : ComplexProjectiveVarietyData)
    (h : SatisfiesWeakGGL X) {f : ℂ → X.Carrier} (hf : X.IsEntireCurve f)
    (hnonconst : ¬ ∀ z₁ z₂, f z₁ = f z₂) :
    ¬ Function.Surjective f := by
  intro hsurj
  obtain ⟨Z, _, hproper, hsub⟩ := h f hf hnonconst
  exact hproper (Set.eq_univ_of_forall fun x => hsub (hsurj x))

/-- Any proper Zariski-closed set containing an exceptional locus is again an exceptional
locus. -/
@[category test, AMS 14 32]
theorem strongGGL_exceptional_locus_subset (X : ComplexProjectiveVarietyData)
    {Z Z' : Set X.Carrier} (_hZ : X.IsZariskiClosed Z) (_hproper : Z ≠ Set.univ)
    (hcontain : ∀ f, X.IsEntireCurve f → ¬ (∀ z₁ z₂, f z₁ = f z₂) → Set.range f ⊆ Z)
    (hsub : Z ⊆ Z') (hZ' : X.IsZariskiClosed Z') (hproper' : Z' ≠ Set.univ) :
    SatisfiesStrongGGL X :=
  ⟨Z', hZ', hproper', fun f hf hnonconst => (hcontain f hf hnonconst).trans hsub⟩

/--
The strong Green–Griffiths–Lang conjecture. If $X$ is a smooth complex projective variety of
general type, then one proper Zariski-closed subset contains the image of every nonconstant
entire curve $\mathbb{C} \to X$.
-/
@[category research open, AMS 14 32]
theorem green_griffiths_lang_conjecture (X : ComplexProjectiveVarietyData)
    (_hX : IsOfGeneralType X) : SatisfiesStrongGGL X := by
  sorry

/--
The weak Green–Griffiths conjecture. If $X$ is a smooth complex projective variety of general
type, then every nonconstant entire curve $\mathbb{C} \to X$ is algebraically degenerate.
-/
@[category research open, AMS 14 32]
theorem green_griffiths_weak_conjecture (X : ComplexProjectiveVarietyData)
    (_hX : IsOfGeneralType X) : SatisfiesWeakGGL X := by
  sorry

end GreenGriffithsLangConjecture
