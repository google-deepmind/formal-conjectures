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
import FormalConjectures.Wikipedia.KeithNumber

/-! A uniqueness certificate for the unknown low bits of a decimal Keith suffix. -/

namespace Keith085

def Dominates : List ℕ → Prop
  | [] => True
  | a :: w => w.sum < a ∧ Dominates w

def value : List ℕ → List Bool → ℕ
  | a :: w, b :: t => (if b then a else 0) + value w t
  | _, _ => 0

def decode : List ℕ → ℕ → List Bool
  | [], _ => []
  | a :: w, n => decide (a ≤ n) :: decode w (if a ≤ n then n - a else n)

theorem bound (w : List ℕ) (u : List Bool) : value w u ≤ w.sum := by
  induction w generalizing u with
  | nil => simp [value]
  | cons a w ih =>
    cases u with
    | nil => simp [value]
    | cons b t =>
      have ht := ih t
      simp only [value, List.sum_cons]
      split <;> omega

theorem recover (w : List ℕ) (u : List Bool) (hw : Dominates w)
    (hu : u.length = w.length) : decode w (value w u) = u := by
  induction w generalizing u with
  | nil => cases u <;> simp_all [decode]
  | cons a w ih =>
    obtain ⟨hl, hd⟩ : w.sum < a ∧ Dominates w := hw
    cases u with
    | nil => simp at hu
    | cons b t =>
      have h := ih t hd (by simpa using hu)
      have ht := lt_of_le_of_lt (bound w t) hl
      cases b with
      | false => simp [value, decode, Nat.not_le.mpr ht, h]
      | true => simp [value, decode, h]

theorem unique_mod (w : List ℕ) (u v : List Bool) (M : ℕ)
    (hw : Dominates w) (hM : w.sum < M)
    (hu : u.length = w.length) (hv : v.length = w.length)
    (h : value w u % M = value w v % M) : u = v := by
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (bound w u) hM),
    Nat.mod_eq_of_lt (lt_of_le_of_lt (bound w v) hM)] at h
  exact (recover w u hw hu).symm.trans ((congrArg (decode w) h).trans (recover w v hw hv))

#print axioms bound
#print axioms recover
#print axioms unique_mod

end Keith085
