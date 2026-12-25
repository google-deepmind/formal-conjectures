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
# Problem 21.126

by I. Soroko (N. Brady)

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.126.
-/

@[expose] public section

namespace Kourovka.«21.126»

/--
The right-angled Artin group $A(\Gamma)$ of a simple graph $\Gamma$: generators are the vertices,
with a commutation relator $uvu^{-1}v^{-1}$ for every edge $\{u, v\}$.
-/
abbrev RightAngledArtinGroup {V : Type*} (Γ : SimpleGraph V) : Type _ :=
  PresentedGroup {r : FreeGroup V | ∃ u v : V, Γ.Adj u v ∧
    r = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹}

/--
A word $u$ is a conjugate of a relator from $R$ or of the inverse of such a relator.
-/
def IsConjugateOfRelator {X : Type*} (R : Set (FreeGroup X)) (u : FreeGroup X) : Prop :=
  ∃ r ∈ R, ∃ g : FreeGroup X, u = g * r * g⁻¹ ∨ u = g * r⁻¹ * g⁻¹

/--
The *area* of a word $w$ with respect to relators $R$: the least number of conjugates of
relators and their inverses whose product is $w$ (zero if $w$ is not in the normal closure,
since the infimum of the empty set of naturals is $0$; such words are excluded below).
-/
noncomputable def relArea {X : Type*} (R : Set (FreeGroup X)) (w : FreeGroup X) : ℕ :=
  sInf {k : ℕ | ∃ l : List (FreeGroup X), l.length = k ∧
    (∀ u ∈ l, IsConjugateOfRelator R u) ∧ l.prod = w}

/-- The length of a word, i.e. the length of its reduced form. -/
noncomputable def wordLength {X : Type*} (w : FreeGroup X) : ℕ :=
  haveI := Classical.decEq X
  (FreeGroup.toWord w).length

/--
$w$ is a null-homotopic word of length at most $n$ for the presentation $\langle X \mid R \rangle$.
-/
def IsNullWord {X : Type*} (R : Set (FreeGroup X)) (n : ℕ) (w : FreeGroup X) : Prop :=
  wordLength w ≤ n ∧ w ∈ Subgroup.normalClosure R

/--
The Dehn function of $\langle X \mid R \rangle$ is *super-exponential* if for every base
$A > 1$ and every $M$, some null-homotopic word of length at most $n$ has area $> M A^n$.
-/
def IsSuperExponentialDehn {X : Type*} (R : Set (FreeGroup X)) : Prop :=
  ∀ A : ℝ, 1 < A → ∀ M : ℝ, ∃ n : ℕ, ∃ w : FreeGroup X,
    IsNullWord R n w ∧ M * A ^ n < relArea R w

/--
The Dehn function is *sub-exponential* if for every $A > 1$, eventually every null-homotopic
word of length at most $n$ has area at most $A^n$.
-/
def IsSubExponentialDehn {X : Type*} (R : Set (FreeGroup X)) : Prop :=
  ∀ A : ℝ, 1 < A → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w : FreeGroup X,
    IsNullWord R n w → (relArea R w : ℝ) ≤ A ^ n

/--
The Dehn function is *bounded by a polynomial* if it is $O(n^d)$ for some degree $d$.
-/
def IsPolynomialBoundedDehn {X : Type*} (R : Set (FreeGroup X)) : Prop :=
  ∃ d : ℕ, ∃ C : ℝ, ∀ n : ℕ, ∀ w : FreeGroup X,
    IsNullWord R n w → (relArea R w : ℝ) ≤ C * ((n : ℝ) + 1) ^ d

/--
A group $H$ *has a finite presentation* $\langle X \mid R \rangle$ with $X$ and $R$ finite.
-/
def HasFinitePresentation (H : Type*) [Group H] : Prop :=
  ∃ (X : Type) (_ : Fintype X) (R : Set (FreeGroup X)), R.Finite ∧
    Nonempty (H ≃* PresentedGroup R)

/--
The Dehn function of a group is a property of any finite presentation; we say that $H$ has a
finite presentation whose Dehn function satisfies $P$.
-/
def HasPresentationWith (H : Type*) [Group H]
    (P : ∀ (X : Type) (_ : Fintype X), Set (FreeGroup X) → Prop) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (R : Set (FreeGroup X)), R.Finite ∧
    Nonempty (H ≃* PresentedGroup R) ∧ P X ‹_› R

/--
Does there exist a finitely presented subgroup of a right-angled Artin group whose Dehn function
is super-exponential?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_126.superExponential :
    ∃ (V : Type) (_ : Finite V) (Γ : SimpleGraph V) (H : Subgroup (RightAngledArtinGroup Γ)),
      HasPresentationWith H (fun X _ R => IsSuperExponentialDehn R) := by
  sorry

/--
Does there exist a finitely presented subgroup of a right-angled Artin group whose Dehn function
is sub-exponential but not bounded by any polynomial?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_126.subExponential :
    ∃ (V : Type) (_ : Finite V) (Γ : SimpleGraph V) (H : Subgroup (RightAngledArtinGroup Γ)),
      HasPresentationWith H
        (fun X _ R => IsSubExponentialDehn R ∧ ¬ IsPolynomialBoundedDehn R) := by
  sorry

/-- The empty product shows that the identity has area $0$. -/
@[category test, AMS 20]
theorem relArea_one {X : Type*} (R : Set (FreeGroup X)) : relArea R (1 : FreeGroup X) = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨[], rfl, by simp, rfl⟩)

/-- The identity is a null-homotopic word of every length bound. -/
@[category test, AMS 20]
theorem isNullWord_one {X : Type*} (R : Set (FreeGroup X)) (n : ℕ) :
    IsNullWord R n (1 : FreeGroup X) :=
  ⟨by simp [wordLength, FreeGroup.toWord_one], Subgroup.one_mem _⟩

end Kourovka.«21.126»
