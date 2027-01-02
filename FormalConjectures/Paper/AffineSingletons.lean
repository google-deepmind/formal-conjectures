/-
Copyright 2027 The Formal Conjectures Authors.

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
# Singleton parts in affine three-space

* P. Gaur, [A sharp fifteen-singleton affine line partition of AG(3,5)](https://github.com/pragyaangaur/discrete-geometry/blob/40abe020654f31cfece723e5c1db6a3ca36d8be3/finite-geometry/manuscripts/quintic-singleton-partition/paper.pdf),
  Theorem 1 and [Question F09](https://github.com/pragyaangaur/discrete-geometry/blob/40abe020654f31cfece723e5c1db6a3ca36d8be3/QUESTIONS.md#f09).
-/

@[expose] public section

namespace AffineSingletons

open Finset

variable {q n : ℕ}

/-- Points of affine three-space over a prime field. -/
abbrev Point (q : ℕ) := Fin 3 → ZMod q

/-- List each singleton once and each line by its affine parameter. Bijectivity
expresses disjoint coverage and rules out zero directions. -/
def points (S : Finset (Point q)) (p v : Fin n → Point q) :
    ↥S ⊕ (Fin n × ZMod q) → Point q
  | .inl x => x.val
  | .inr (j, t) => fun i => p j i + t * v j i

/-- No affine line consists entirely of singleton parts. -/
def noLine [Fact q.Prime] (S : Finset (Point q)) : Prop :=
  ∀ a b : ↥S, a.val ≠ b.val →
    ¬ univ.image (fun t : ZMod q => fun i => a.val i + t * (b.val i - a.val i)) ⊆ S

/-- An irreducible partition with $3q$ singleton parts. A proper affine subspace
formed by several parts would be a singleton-covered line or a plane. The last
condition excludes planes since each nonzero normal has a transverse line. -/
def Attains (q : ℕ) [Fact q.Prime] : Prop :=
  ∃ (S : Finset (Point q)) (n : ℕ) (p v : Fin n → Point q),
    S.card = 3 * q ∧ Function.Bijective (points S p v) ∧ noLine S ∧
    ∀ a : Point q, a ≠ 0 → ∃ j, ∑ i, a i * v j i ≠ 0

namespace Quintic

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Base points from Theorem 1. -/
def bases : Fin 22 → Point 5 := ![
  ![1, 4, 0], ![0, 0, 4], ![2, 0, 4], ![4, 0, 0], ![3, 0, 3],
  ![0, 3, 1], ![0, 1, 2], ![0, 0, 0], ![0, 2, 0], ![0, 1, 3],
  ![0, 1, 0], ![0, 3, 0], ![0, 4, 3], ![0, 0, 2], ![0, 0, 3],
  ![0, 2, 3], ![0, 3, 3], ![0, 4, 2], ![0, 3, 2], ![0, 2, 1],
  ![0, 4, 1], ![0, 1, 1]]

/-- Directions from Theorem 1. -/
def directions : Fin 22 → Point 5 := ![
  ![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![0, 1, 2], ![0, 1, 4],
  ![1, 0, 1], ![1, 0, 2], ![1, 0, 3], ![1, 0, 4], ![1, 1, 4],
  ![1, 2, 1], ![1, 2, 2], ![1, 2, 3], ![1, 2, 4], ![1, 3, 0],
  ![1, 3, 1], ![1, 3, 2], ![1, 3, 3], ![1, 4, 1], ![1, 4, 2],
  ![1, 4, 3], ![1, 4, 4]]

/-- Singleton points from Theorem 1. -/
def singletons : Finset (Point 5) := {
  ![0, 0, 1], ![0, 2, 2], ![0, 4, 0], ![1, 0, 1], ![1, 1, 2],
  ![1, 3, 0], ![2, 1, 2], ![2, 2, 0], ![2, 4, 1], ![3, 0, 1],
  ![3, 2, 0], ![3, 3, 2], ![4, 1, 1], ![4, 3, 2], ![4, 4, 0]}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- The construction in Theorem 1 of FG015 attains the bound at five. -/
@[category research solved, AMS 5 51]
theorem five : Attains 5 := by
  refine ⟨singletons, 22, bases, directions, by decide, ?_, ?_, ?_⟩
  · let F := points singletons bases directions
    let U : Finset (↥singletons ⊕ (Fin 22 × ZMod 5)) := univ
    have h : (U.image F).card = 125 := by decide
    have hd : U.card = 125 := by decide
    have hc : (univ : Finset (Point 5)).card = 125 := by decide
    have he : U.image F = univ :=
      eq_of_subset_of_card_le (subset_univ _) (hc.trans h.symm).le
    constructor
    · exact fun x y hxy => card_image_iff.mp (h.trans hd.symm) (mem_univ x) (mem_univ y) hxy
    · intro y
      have hy : y ∈ U.image F := by rw [he]; exact mem_univ _
      obtain ⟨x, _, hx⟩ := mem_image.mp hy
      exact ⟨x, hx⟩
  · unfold noLine
    decide
  · decide

end Quintic

/-- The primes above five attaining the singleton bound. -/
def primes.answer : Set ℕ := by sorry

/-- Question F09. For which primes above five does an irreducible line-and-singleton
partition of affine three-space have exactly $3q$ singleton parts? -/
@[category research open, question value, AMS 5 51]
theorem primes : {q : ℕ | 5 < q ∧ ∃ _ : Fact q.Prime, Attains q} = primes.answer := by
  sorry

end AffineSingletons
