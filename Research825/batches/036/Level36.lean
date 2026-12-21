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
import Std

/-! Level sets of one-dimensional profiles and the converse incidence criterion. -/
namespace Level36

variable {X Y S I T : Type}

/-- Only attained values need a description. -/
def Levels (q : I → X → S) (u : X → Y) : Prop :=
  ∀ y, (∃ x, u x = y) → ∃ i c, ∀ x, u x = y ↔ q i x = c

def SameFibres (q : X → S) (u : X → Y) : Prop :=
  ∀ x z, u x = u z ↔ q x = q z

/-- Distinct labels describe nonparallel directions. -/
def Cross (q : I → X → S) : Prop :=
  ∀ i j, i ≠ j → ∀ c d, ∃ x, q i x = c ∧ q j x = d

theorem orderInjective [LT S] [LT Y]
    (tri : ∀ a b : S, a < b ∨ a = b ∨ b < a)
    (irr : ∀ y : Y, ¬ y < y) (f : S → Y)
    (inc : ∀ a b, a < b → f a < f b) :
    ∀ a b, f a = f b → a = b := by
  intro a b eq
  rcases tri a b with h | h | h
  · have l := inc a b h
    rw [eq] at l
    exact (irr _ l).elim
  · exact h
  · have l := inc b a h
    rw [eq] at l
    exact (irr _ l).elim

/-- A nonconstant restriction rules out a constant coordinate on that line. -/
theorem transverse (q : X → S) (u : X → Y) (F : S → Y)
    (rep : ∀ x, u x = F (q x)) (line : T → X)
    (a b : T) (sep : u (line a) ≠ u (line b)) :
    q (line a) ≠ q (line b) := by
  intro e
  apply sep
  rw [rep, rep (line b), e]

/-- Recover injectivity on the full profile domain from one transversal. -/
theorem profileInjective (q : X → S) (u : X → Y) (F : S → Y)
    (rep : ∀ x, u x = F (q x)) (line : T → X)
    (onto : ∀ s, ∃ t, q (line t) = s)
    (inj : ∀ t r, u (line t) = u (line r) → t = r) :
    ∀ a b, F a = F b → a = b := by
  intro a b eq
  obtain ⟨t, rfl⟩ := onto a
  obtain ⟨r, rfl⟩ := onto b
  rw [← rep, ← rep] at eq
  rw [inj t r eq]

theorem sameFromProfile (q : X → S) (u : X → Y) (F : S → Y)
    (rep : ∀ x, u x = F (q x)) (inj : ∀ a b, F a = F b → a = b) :
    SameFibres q u := by
  intro x z
  rw [rep x, rep z]
  exact ⟨inj _ _, congrArg F⟩

theorem atRange (q : I → X → S) (u : X → Y) (i : I)
    (same : SameFibres (q i) u) : Levels q u := by
  rintro y ⟨x, rfl⟩
  exact ⟨i, q i x, fun z => same z x⟩

/-- Two distinct values have disjoint preimages. -/
theorem parallel (q : I → X → S) (cross : Cross q) (u : X → Y)
    {i j : I} {c d : S} {a b : Y} (ne : a ≠ b)
    (ha : ∀ x, u x = a ↔ q i x = c)
    (hb : ∀ x, u x = b ↔ q j x = d) : i = j := by
  apply Classical.byContradiction
  intro nij
  obtain ⟨x, h, k⟩ := cross i j nij c d
  exact ne (((ha x).mpr h).symm.trans ((hb x).mpr k))

/-- The order of quantifiers can be strengthened to a single direction. -/
theorem commonDirection (q : I → X → S) (cross : Cross q) (u : X → Y)
    (base : X) : Levels q u ↔ ∃ i, SameFibres (q i) u := by
  constructor
  · intro levels
    obtain ⟨i, c, hc⟩ := levels (u base) ⟨base, rfl⟩
    refine ⟨i, ?_⟩
    intro x z
    by_cases hz : u z = u base
    · rw [hz, hc x, (hc z).mp hz]
    · obtain ⟨j, d, hd⟩ := levels (u z) ⟨z, rfl⟩
      have e := parallel q cross u hz hd hc
      subst j
      rw [hd x, (hd z).mp rfl]
  · rintro ⟨i, h⟩
    exact atRange q u i h

/-- On a right inverse one reads off the profile without a choice of witnesses per level. -/
theorem recover (q : X → S) (u : X → Y) (same : SameFibres q u)
    (sectionMap : S → X) (sec : ∀ s, q (sectionMap s) = s) :
    (∀ x, u x = u (sectionMap (q x))) ∧
    (∀ a b, u (sectionMap a) = u (sectionMap b) → a = b) := by
  constructor
  · intro x
    exact (same _ _).mpr (sec _).symm
  · intro a b h
    have e := (same _ _).mp h
    rwa [sec, sec] at e

/-- Tail coordinates parameterize the whole level, with a two-sided inverse. -/
theorem parameterize (q : X → S) (u : X → Y) (same : SameFibres q u)
    (tail : X → T) (chart : S → T → X)
    (coord : ∀ s z, q (chart s z) = s)
    (right : ∀ s z, tail (chart s z) = z)
    (left : ∀ x, chart (q x) (tail x) = x)
    (x : X) :
    (∀ z, u (chart (q x) z) = u x ∧ tail (chart (q x) z) = z) ∧
    (∀ w, u w = u x → chart (q x) (tail w) = w) := by
  constructor
  · intro z
    exact ⟨(same _ _).mpr (coord _ _), right _ _⟩
  · intro w e
    rw [← (same _ _).mp e, left]

#print axioms orderInjective
#print axioms transverse
#print axioms profileInjective
#print axioms sameFromProfile
#print axioms atRange
#print axioms parallel
#print axioms commonDirection
#print axioms recover
#print axioms parameterize
end Level36
