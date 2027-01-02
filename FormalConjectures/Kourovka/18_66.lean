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
# Problem 18.66

by N. Yu. Makarenko, E. I. Khukhro, P. Shumyatsky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.66.
-/

@[expose] public section

open Subgroup

namespace Kourovka.«18.66»

/--
Suppose that a finite group $G$ admits a Frobenius group of automorphisms $FH$ with kernel $F$
and complement $H$ such that $GF$ is also a Frobenius group with kernel $G$ and complement $F$.
Is the derived length of $G$ bounded in terms of $|H|$ and the derived length of $C_G(H)$?

The condition on $GF$ means that every nontrivial element of $F$ acts fixed-point-freely on $G$.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_66 :
    ∀ a b : ℕ, ∃ c : ℕ, ∀ (G : Type) (_ : Group G), Finite G →
      ∀ F H : Subgroup (MulAut G), IsFrobeniusPair F H →
        (∀ φ ∈ F, φ ≠ 1 → ∀ g : G, φ g = g → g = 1) →
        Nat.card H = a → Group.derivedLength (FixedPoints.subgroup H G) = b →
          Group.IsSolvable G ∧ Group.derivedLength G ≤ c := by
  sorry

/-- Every element is fixed by the trivial group of automorphisms. -/
@[category test, AMS 20]
theorem fixedPoints_bot (G : Type*) [Group G] :
    FixedPoints.subgroup (⊥ : Subgroup (MulAut G)) G = ⊤ := by
  ext g
  simp [FixedPoints.mem_subgroup]

end Kourovka.«18.66»
