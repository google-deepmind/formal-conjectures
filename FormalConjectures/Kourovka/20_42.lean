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
# Problem 20.42

by S. Kionke

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.42.
-/

@[expose] public section

namespace Kourovka.«20.42»

/--
A group $G$ is *amenable* if it satisfies the Følner condition: for every finite subset
$K \subseteq G$ and every $\varepsilon > 0$ there is a nonempty finite subset $F \subseteq G$
such that $|kF \setminus F| \le \varepsilon |F|$ for all $k \in K$.
-/
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∀ K : Finset G, ∀ ε : ℝ, 0 < ε →
    ∃ F : Set G, F.Finite ∧ F.Nonempty ∧
      ∀ k ∈ K, (((fun x => k * x) '' F) \ F).ncard ≤ ε * F.ncard

/--
A group $G$ *satisfies a nontrivial group law* if there is a nontrivial word
$w \in F_n$ in the free group on $n$ generators such that $w(g_1, \ldots, g_n) = 1$ for all
$g_1, \ldots, g_n \in G$.
-/
def SatisfiesNontrivialLaw (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (w : FreeGroup (Fin n)), w ≠ 1 ∧ ∀ v : Fin n → G, FreeGroup.lift v w = 1

/--
(Y. Cornulier, A. Mann, A. Thom). Does there exist a finitely generated residually finite group
that is not (elementary) amenable and satisfies a nontrivial group law?

The parenthetical "(elementary)" is kept from the notebook. The statement below uses amenability;
every elementary amenable group is amenable, so a group that is not amenable is not elementary
amenable.
-/
@[category research open, question, AMS 20]
theorem kourovka_20_42 :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ Group.ResiduallyFinite G ∧
      ¬ IsAmenable G ∧ SatisfiesNontrivialLaw G := by
  sorry

/-- Every finite group is amenable: take $F$ to be the whole group. -/
@[category test, AMS 20]
theorem isAmenable_of_finite (G : Type*) [Group G] [Finite G] : IsAmenable G := by
  intro K ε hε
  refine ⟨Set.univ, Set.finite_univ, Set.univ_nonempty, fun k _ => ?_⟩
  have h : ((fun x => k * x) '' (Set.univ : Set G)) \ Set.univ = ∅ := by
    simp
  rw [h]
  simp only [Set.ncard_empty, Nat.cast_zero]
  positivity

/-- Every abelian group satisfies the nontrivial law $[x, y] = x y x^{-1} y^{-1}$. -/
@[category test, AMS 20]
theorem satisfiesNontrivialLaw_of_comm (G : Type*) [CommGroup G] :
    SatisfiesNontrivialLaw G := by
  refine ⟨2, FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹, ?_, ?_⟩
  · intro h
    have := congrArg (FreeGroup.lift (fun i : Fin 2 => FreeGroup.of i)) h
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, map_one] at this
    revert this
    decide
  · intro v
    simp [mul_comm]

end Kourovka.«20.42»
