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
# Is the rim of a wheel of a neural code never a codeword?

*Reference:* [arxiv/2108.04995](https://arxiv.org/abs/2108.04995)
**Wheels: A new criterion for non-convexity of neural codes**
by *A. Ruys de Perez, L. F. Matusevich, A. Shiu*

Conjecture 5.10 (i) of the reference. Still a conjecture in
[arxiv/2510.20323](https://arxiv.org/abs/2510.20323) (v1, 23 October 2025).

A *wheel* of a code is a wheel of every realization of the code by open sets, in
every dimension; the segment of condition W(iii) is asked only when the four sets
it names are convex, as in the reference.
-/

@[expose] public section

namespace Arxiv.«2108.04995»

/-- The open sets `U 0, …, U (n-1)` of `ℝ^d` realize the code `C`: a set `σ` of neurons is a
codeword exactly when some point lies in `U i` for every `i ∈ σ` and in no other `U j`. -/
def Realizes {n d : ℕ} (C : Set (Finset (Fin n))) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, IsOpen (U i)) ∧
    ∀ σ : Finset (Fin n), σ ∈ C ↔ ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- `U_σ`: the points that lie in `U i` for every `i ∈ σ` (the whole space when `σ` is empty). -/
def region {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ : Finset (Fin n)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i ∈ σ, x ∈ U i}

/-- `(a, b, c, t)` is a wheel of the realization `U` (Definition 3.1 of the reference):
conditions W(i), W(ii), W(iii). -/
def IsWheelOf {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (a b c t : Finset (Fin n)) : Prop :=
  (region U a ∩ region U b = region U a ∩ region U b ∩ region U c ∧
    region U a ∩ region U c = region U a ∩ region U b ∩ region U c ∧
    region U b ∩ region U c = region U a ∩ region U b ∩ region U c ∧
    (region U a ∩ region U b ∩ region U c).Nonempty) ∧
  region U a ∩ region U b ∩ region U c ∩ region U t = ∅ ∧
  (Convex ℝ (region U t) → Convex ℝ (region U a ∩ region U t) → Convex ℝ (region U b ∩ region U t) →
    Convex ℝ (region U c ∩ region U t) →
    ∃ x ∈ region U a ∩ region U t, ∃ y ∈ region U c ∩ region U t,
      (segment ℝ x y ∩ (region U b ∩ region U t)).Nonempty)

/-- A wheel of the code: a wheel of every realization of it by open sets, in every dimension. -/
def IsWheel {n : ℕ} (C : Set (Finset (Fin n))) (a b c t : Finset (Fin n)) : Prop :=
  ∀ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Realizes C U → IsWheelOf U a b c t

/-- The rim of a wheel of a code is not a codeword. -/
@[category research open, question, AMS 52 92]
theorem wheel_rim_not_codeword (n : ℕ) (C : Set (Finset (Fin n))) (h0 : ∅ ∈ C)
    (a b c t : Finset (Fin n)) (h : IsWheel C a b c t) :
    t ∉ C := by
  sorry

end Arxiv.«2108.04995»
