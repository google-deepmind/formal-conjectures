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
# Problem 15.99

by W. J. Shi

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.99.
-/

@[expose] public section

open CategoryTheory

namespace Kourovka.«15.99»

/--
$f(n)$, the number of isomorphism classes of finite groups of order $n$.

The groups are the objects of `FiniteGrp.{0}`, the category of finite groups in the lowest
universe; every finite group is isomorphic to one of them. Two objects are in the same class if
`Nonempty (G ≅ H)` (`CategoryTheory.isIsomorphicSetoid`).
-/
noncomputable def f (n : ℕ) : ℕ :=
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}).ncard

/-- There are no groups of order $0$. -/
@[category test, AMS 20]
theorem f_zero : f 0 = 0 := by
  have h : {G : FiniteGrp.{0} | Nat.card G = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun G hG ↦ Nat.card_pos.ne' hG
  simp [f, h]

/-- There is exactly one group of order $1$ up to isomorphism. -/
@[category test, AMS 20]
theorem f_one : f 1 = 1 := by
  have hmem : FiniteGrp.of (ULift.{0} PUnit) ∈ {G : FiniteGrp.{0} | Nat.card G = 1} := by
    show Nat.card (ULift.{0} PUnit) = 1
    simp
  rw [f, Set.ncard_eq_one]
  refine ⟨Quotient.mk _ (FiniteGrp.of (ULift.{0} PUnit)), ?_⟩
  ext q
  simp only [Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨G, hG, rfl⟩
    have hG1 : Nat.card G = 1 := hG
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hG1).1
    apply Quotient.sound
    show Nonempty (G ≅ FiniteGrp.of (ULift.{0} PUnit))
    refine ⟨⟨FiniteGrp.ofHom (1 : G →* ULift.{0} PUnit),
      FiniteGrp.ofHom (1 : ULift.{0} PUnit →* G), ?_, ?_⟩⟩
    · ext x
      exact @Subsingleton.elim _ (Nat.card_eq_one_iff_unique.mp hG1).1 _ _
    · ext x
      exact @Subsingleton.elim _
        (Nat.card_eq_one_iff_unique.mp (show Nat.card (ULift.{0} PUnit) = 1 by simp)).1 _ _
  · rintro rfl
    exact ⟨_, hmem, rfl⟩

/--
Let $f(n)$ be the number of isomorphism classes of finite groups of order $n$. Is it true that
the equation $f(n) = k$ has a solution for any positive integer $k$?

The answer is affirmative for all $k \leqslant 1000$ (G. M. Wei, Southeast Asian Bull. Math., 22,
no. 1 (1998), 93–102).
-/
@[category research open, question, AMS 20]
theorem kourovka_15_99 : ∀ k : ℕ, 0 < k → ∃ n : ℕ, f n = k := by
  sorry

end Kourovka.«15.99»
