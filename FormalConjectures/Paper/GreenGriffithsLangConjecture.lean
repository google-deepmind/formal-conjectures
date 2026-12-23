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

The Green–Griffiths–Lang conjecture is a fundamental open problem in complex algebraic geometry
concerning entire holomorphic curves in smooth complex projective varieties of general type.

- **Weak Green–Griffiths conjecture:** Every nonconstant entire holomorphic curve
  $f : \mathbb{C} \to X$ into a smooth complex projective variety $X$ of general type is
  algebraically degenerate (its image is contained in a proper Zariski-closed subvariety of $X$).
- **Strong Green–Griffiths–Lang conjecture:** There exists a single proper Zariski-closed
  subvariety $Y \subsetneq X$ containing the image of every nonconstant entire holomorphic curve
  $f : \mathbb{C} \to X$.

Here we formalize both conjectures for smooth complex projective hypersurfaces
$X = V(F) \subset \mathbb{P}^{n+1}(\mathbb{C})$ of degree $d \ge n + 3$. By the adjunction
formula, the canonical bundle is $K_X \cong \mathcal{O}_X(d - n - 2)$, which is ample precisely
when $d \ge n + 3$, so these hypersurfaces are smooth complex projective varieties of general type
(see [De12, Conjecture 4.9 and §9]).

*References:*
- [GG80] M. Green and P. Griffiths, *Two applications of algebraic geometry to entire holomorphic
  mappings*, The Chern Symposium 1979 (Berkeley, 1979), Springer, 1980, pp. 41–74.
- [La86] S. Lang, *Hyperbolic and Diophantine analysis*, Bull. Amer. Math. Soc. **14** (1986),
  159–205.
- [De12] J.-P. Demailly, *Hyperbolic algebraic varieties and holomorphic differential equations*,
  Acta Math. Vietnam. **37** (2012), 441–512.
- [Br17] D. Brotbek, *On the hyperbolicity of general hypersurfaces*, Publ. Math. IHÉS **126**
  (2017), 1–34.
-/

@[expose] public section

namespace GreenGriffithsLangConjecture

/-- A smooth complex projective hypersurface $X = V(F) \subset \mathbb{P}^{n+1}(\mathbb{C})$ of
degree $d$. -/
structure SmoothProjectiveHypersurface (n d : ℕ) where
  /-- The defining homogeneous polynomial $F \in \mathbb{C}[X_0, \dots, X_{n+1}]$. -/
  poly : MvPolynomial (Fin (n + 2)) ℂ
  /-- $F$ is homogeneous of degree $d$. -/
  isHomogeneous : poly.IsHomogeneous d
  /-- Smoothness (Jacobian criterion): at every nonzero zero of $F$, some partial derivative is
  nonzero. -/
  isSmooth : ∀ z : Fin (n + 2) → ℂ, z ≠ 0 → MvPolynomial.eval z poly = 0 →
    ∃ i : Fin (n + 2), MvPolynomial.eval z (MvPolynomial.pderiv i poly) ≠ 0

/-- By the adjunction formula $K_X \cong \mathcal{O}_X(d - n - 2)$, a smooth projective
hypersurface of dimension $n \ge 1$ and degree $d$ in $\mathbb{P}^{n+1}(\mathbb{C})$ is of
general type when $d \ge n + 3$. -/
def SmoothProjectiveHypersurface.IsOfGeneralType {n d : ℕ}
    (_X : SmoothProjectiveHypersurface n d) : Prop :=
  1 ≤ n ∧ n + 3 ≤ d

/-- An entire holomorphic curve $f : \mathbb{C} \to X \subset \mathbb{P}^{n+1}(\mathbb{C})$, 
represented in homogeneous coordinates by a nowhere-vanishing holomorphic lift
$\tilde{f} : \mathbb{C} \to \mathbb{C}^{n+2} \setminus \{0\}$ landing in $V(F)$. -/
def SmoothProjectiveHypersurface.IsEntireCurve {n d : ℕ}
    (X : SmoothProjectiveHypersurface n d) (f : ℂ → Fin (n + 2) → ℂ) : Prop :=
  (∀ i : Fin (n + 2), Differentiable ℂ (fun z => f z i)) ∧
  (∀ z : ℂ, f z ≠ 0) ∧
  (∀ z : ℂ, MvPolynomial.eval (f z) X.poly = 0)

/-- An entire curve in homogeneous coordinates is projectively nonconstant if its image in
$\mathbb{P}^{n+1}(\mathbb{C})$ is not a single point, i.e., there exist two points whose
homogeneous coordinate vectors are not scalar multiples of one another. -/
def IsProjectivelyNonconstant {n : ℕ} (f : ℂ → Fin (n + 2) → ℂ) : Prop :=
  ∃ z₁ z₂ : ℂ, ∀ c : ℂ, f z₁ ≠ c • f z₂

/-- A homogeneous polynomial $G \in \mathbb{C}[X_0, \dots, X_{n+1}]$ cuts out a proper
Zariski-closed subset of $X = V(F)$ when $G$ does not vanish identically on $X$. -/
def SmoothProjectiveHypersurface.CutsProperClosedSubset {n d : ℕ}
    (X : SmoothProjectiveHypersurface n d) (G : MvPolynomial (Fin (n + 2)) ℂ) : Prop :=
  (∃ m : ℕ, G.IsHomogeneous m) ∧
  (∃ z : Fin (n + 2) → ℂ, z ≠ 0 ∧ MvPolynomial.eval z X.poly = 0 ∧ MvPolynomial.eval z G ≠ 0)

/-- The image of an entire curve $f : \mathbb{C} \to X$ is contained in the hypersurface section
$V(G) \cap X$. -/
def ImageInZeroLocus {n : ℕ} (f : ℂ → Fin (n + 2) → ℂ)
    (G : MvPolynomial (Fin (n + 2)) ℂ) : Prop :=
  ∀ z : ℂ, MvPolynomial.eval (f z) G = 0

/-- $X$ satisfies the weak Green–Griffiths conjecture if every projectively nonconstant entire
curve $\mathbb{C} \to X$ is algebraically degenerate (lies in a proper Zariski-closed subset). -/
def SatisfiesWeakGGL {n d : ℕ} (X : SmoothProjectiveHypersurface n d) : Prop :=
  ∀ f : ℂ → Fin (n + 2) → ℂ, X.IsEntireCurve f → IsProjectivelyNonconstant f →
    ∃ G : MvPolynomial (Fin (n + 2)) ℂ, X.CutsProperClosedSubset G ∧ ImageInZeroLocus f G

/-- $X$ satisfies the strong Green–Griffiths–Lang conjecture if a single proper Zariski-closed
subset of $X$ contains the image of every projectively nonconstant entire curve
$\mathbb{C} \to X$. -/
def SatisfiesStrongGGL {n d : ℕ} (X : SmoothProjectiveHypersurface n d) : Prop :=
  ∃ G : MvPolynomial (Fin (n + 2)) ℂ, X.CutsProperClosedSubset G ∧
    ∀ f : ℂ → Fin (n + 2) → ℂ, X.IsEntireCurve f → IsProjectivelyNonconstant f →
      ImageInZeroLocus f G

/-- The strong Green–Griffiths–Lang property implies the weak property. -/
@[category test, AMS 14 32]
theorem strongGGL_implies_weakGGL {n d : ℕ} (X : SmoothProjectiveHypersurface n d)
    (h : SatisfiesStrongGGL X) : SatisfiesWeakGGL X := by
  obtain ⟨G, hG, hcontain⟩ := h
  intro f hf hnonconst
  exact ⟨G, hG, hcontain f hf hnonconst⟩

/-- A constant homogeneous lift is not projectively nonconstant. -/
@[category test, AMS 14 32]
theorem not_isProjectivelyNonconstant_const {n : ℕ} (v : Fin (n + 2) → ℂ) :
    ¬ IsProjectivelyNonconstant (fun _ : ℂ => v) := by
  rintro ⟨_, _, h⟩
  exact h 1 (by simp)

/-- The Fermat quintic surface $X_0^5 + X_1^5 + X_2^5 + X_3^5 = 0$ in $\mathbb{P}^3(\mathbb{C})$
is a smooth complex projective hypersurface of general type ($n = 2$, $d = 5 \ge n + 3$). -/
@[category test, AMS 14 32]
theorem fermat_quintic_isSmooth_and_generalType :
    ∃ X : SmoothProjectiveHypersurface 2 5, X.IsOfGeneralType := by
  let F : MvPolynomial (Fin 4) ℂ := ∑ i : Fin 4, (MvPolynomial.X i) ^ 5
  have hhom : F.IsHomogeneous 5 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow 5
  have hsmooth : ∀ z : Fin 4 → ℂ, z ≠ 0 → MvPolynomial.eval z F = 0 →
      ∃ i : Fin 4, MvPolynomial.eval z (MvPolynomial.pderiv i F) ≠ 0 := by
    intro z hz _
    have hex : ∃ i : Fin 4, z i ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hp : MvPolynomial.pderiv i F = 5 * (MvPolynomial.X i) ^ 4 := by
      simp [F, map_sum, MvPolynomial.pderiv_X, Pi.single_apply]
    rw [hp]
    simp [hi]
  exact ⟨⟨F, hhom, hsmooth⟩, ⟨by omega, by omega⟩⟩

/--
The strong Green–Griffiths–Lang conjecture for smooth complex projective hypersurfaces of general
type: if $X = V(F) \subset \mathbb{P}^{n+1}(\mathbb{C})$ is a smooth hypersurface of degree
$d \ge n + 3$ ($n \ge 1$), then a single proper Zariski-closed subset contains the image of every
projectively nonconstant entire holomorphic curve $\mathbb{C} \to X$.
-/
@[category research open, AMS 14 32]
theorem green_griffiths_lang_conjecture {n d : ℕ} (X : SmoothProjectiveHypersurface n d)
    (hX : X.IsOfGeneralType) : SatisfiesStrongGGL X := by
  sorry

/--
The weak Green–Griffiths conjecture for smooth complex projective hypersurfaces of general type:
if $X = V(F) \subset \mathbb{P}^{n+1}(\mathbb{C})$ is a smooth hypersurface of degree
$d \ge n + 3$ ($n \ge 1$), then every projectively nonconstant entire holomorphic curve
$\mathbb{C} \to X$ is algebraically degenerate.
-/
@[category research open, AMS 14 32]
theorem green_griffiths_weak_conjecture {n d : ℕ} (X : SmoothProjectiveHypersurface n d)
    (hX : X.IsOfGeneralType) : SatisfiesWeakGGL X := by
  sorry

end GreenGriffithsLangConjecture
