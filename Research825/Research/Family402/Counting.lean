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

/-! Counting lemma for the family of counterexamples to WOW II, conjecture 402.
The set is represented by its membership bits. The two leaves of each
attached triangle are recorded as a pair. The graph-to-list translation is
given in README.md. Only one selected exterior vertex is needed in the bound. -/

namespace Family402
abbrev Pair := Bool × Bool

def cost (p : Pair) : Nat := p.1.toNat + p.2.toNat

def supported (h : Bool) (p : Pair) : Prop :=
  (p.1 = false → h = true ∧ p.2 = true) ∧
  (p.2 = false → h = true ∧ p.1 = true)

theorem triangle (h : Bool) (p : Pair) (ok : supported h p) :
    1 ≤ cost p ∧ 2 ≤ h.toNat + cost p := by
  rcases p with ⟨x, y⟩
  cases h <;> cases x <;> cases y <;> simp_all [cost, supported]

theorem pairs (h : Bool) (xs : List Pair) (ok : ∀ p ∈ xs, supported h p) :
    xs.length ≤ (xs.map cost).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have a := (triangle h p (ok p (by simp))).1
    have b := ih (fun q hq => ok q (List.mem_cons_of_mem _ hq))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem side (h : Bool) (xs : List Pair) (pos : 0 < xs.length)
    (ok : ∀ p ∈ xs, supported h p) :
    xs.length + 1 ≤ h.toNat + (xs.map cost).sum := by
  cases xs with
  | nil => simp at pos
  | cons p xs =>
    have a := (triangle h p (ok p (by simp))).2
    have b := pairs h xs (fun q hq => ok q (List.mem_cons_of_mem _ hq))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Two disjoint hubs with r pendant triangles each, and a nonempty
exterior in which each vertex sees at most one hub and no triangle tip.
The second inequality quantifies the failure of the proposed constant 4. -/
theorem obstruction (r : Nat) (hr : 0 < r)
    (h k : Bool) (xs ys : List Pair) (e : Nat)
    (hx : xs.length = r) (hy : ys.length = r)
    (xok : ∀ p ∈ xs, supported h p) (yok : ∀ p ∈ ys, supported k p)
    (outside : 0 < e) :
    let count := h.toNat + (xs.map cost).sum + k.toNat + (ys.map cost).sum + e
    2*r+3 ≤ count ∧ 4 < count := by
  have a := side h xs (by omega) xok
  have b := side k ys (by omega) yok
  dsimp
  omega

/-- Both hubs, one tip of each triangle, and one exterior vertex. -/
theorem attainment (r : Nat) :
    let xs := List.replicate r (true, false)
    (∀ p ∈ xs, supported true p) ∧
      1 + (xs.map cost).sum + 1 + (xs.map cost).sum + 1 = 2*r+3 := by
  dsimp
  constructor
  · intro p hp
    have h := List.mem_replicate.mp hp
    rw [h.2]
    simp [supported]
  · have aux : ∀ m : Nat, ((List.replicate m (true, false)).map cost).sum = m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.replicate_succ, List.map_cons, List.sum_cons, ih]
        change 1 + m = m + 1
        omega
    rw [aux]
    omega

#print axioms Family402.obstruction
#print axioms Family402.attainment
end Family402
