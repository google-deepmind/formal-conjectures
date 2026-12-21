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

/-! Lower bound for a support in which short projections never isolate a word. -/
namespace Cuts29

variable {X I D : Type} (entry : X → I → D)

def NoSingleton (k : Nat) (L : List X) : Prop :=
  ∀ x ∈ L, ∀ J : List I, J.length ≤ k →
    ∃ y ∈ L, x ≠ y ∧ ∀ i ∈ J, entry x i = entry y i

theorem partition (p : X → Bool) (L : List X) :
    (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases h : p x <;> simp [List.filter_cons,h] <;> omega

theorem restrictCut (k : Nat) (L : List X) (h : NoSingleton entry (k+1) L)
    (i : I) (p : D → Bool) :
    NoSingleton entry k (L.filter fun z => p (entry z i)) := by
  intro x hx J len
  obtain ⟨a,b⟩ := List.mem_filter.mp hx
  obtain ⟨y,hy,ne,e⟩ := h x a (i::J) (by simp [len])
  refine ⟨y,List.mem_filter.mpr ⟨hy,?_⟩,ne,fun j hj => e j (by simp [hj])⟩
  rw [← e i (by simp)]
  exact b

theorem tree [DecidableEq D] (dist : ∀ x y, x ≠ y → ∃ i, entry x i ≠ entry y i)
    (k : Nat) (L : List X) (h : NoSingleton entry k L) (x : X) (hx : x ∈ L) :
    2^(k+1) ≤ L.length := by
  induction k generalizing L x with
  | zero =>
    obtain ⟨y,hy,ne,_⟩ := h x hx [] (by simp)
    obtain ⟨i,d⟩ := dist x y ne
    let p := fun z => decide (entry z i = entry x i)
    have a := List.length_pos_of_mem (show x ∈ L.filter p from
      List.mem_filter.mpr ⟨hx,by simp [p]⟩)
    have b := List.length_pos_of_mem (show y ∈ L.filter (fun z => !p z) from
      List.mem_filter.mpr ⟨hy,by simp [p,Ne.symm d]⟩)
    have := partition p L
    omega
  | succ k ih =>
    obtain ⟨y,hy,ne,_⟩ := h x hx [] (by simp)
    obtain ⟨i,d⟩ := dist x y ne
    let p := fun z => decide (z = entry x i)
    have a := ih _ (restrictCut entry k L h i p) x
      (List.mem_filter.mpr ⟨hx,by simp [p]⟩)
    have b := ih _ (restrictCut entry k L h i (fun v => !p v)) y
      (List.mem_filter.mpr ⟨hy,by simp [p,Ne.symm d]⟩)
    have u := Nat.add_le_add a b
    rw [partition (fun z => p (entry z i)) L] at u
    rw [Nat.pow_succ]
    omega

theorem support (k t f m u : Nat) (gap : 2^(k+1) ≤ f)
    (mass : u+t = m) (large : 2*t ≤ f) :
    m + 2^k ≤ u+f := by
  rw [Nat.pow_succ] at gap
  omega

#print axioms partition
#print axioms restrictCut
#print axioms tree
#print axioms support

end Cuts29
