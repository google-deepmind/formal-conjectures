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

/-! A modular certificate for finite subset sum independence. -/
namespace Sidon23

def load (r : Int → Int) : List Int → Nat
  | [] => 0
  | x :: L => (r x).natAbs + load r L

def value (r : Int → Int) : List Int → Int
  | [] => 0
  | x :: L => r x + value r L

def Independent (A : Int → Prop) : Prop :=
  ∀ S T : List Int, S.Nodup → T.Nodup → (∀ x ∈ S, A x) → (∀ x ∈ T, A x) →
    S.sum = T.sum → ∀ x, x ∈ S ↔ x ∈ T

def Peels (A : Int → Prop) : Prop :=
  ∀ U : List Int, U.Nodup → (∀ x ∈ U, A x) → U ≠ [] →
    ∃ (d : Int) (r : Int → Int) (x : Int), x ∈ U ∧
      (∀ y ∈ U, d ∣ y - r y) ∧
      load r U < 2 * (r x).natAbs ∧ 2 * (r x).natAbs ≤ d.natAbs

theorem load_append (r : Int → Int) (S T : List Int) :
    load r (S ++ T) = load r S + load r T := by
  induction S with
  | nil => simp [load]
  | cons x L ih => simp only [List.cons_append, load, ih]; omega

theorem bound (r : Int → Int) (S : List Int) :
    (value r S).natAbs ≤ load r S := by
  induction S with
  | nil => simp [value, load]
  | cons x L ih =>
    rw [load, value]
    have := Int.natAbs_add_le (r x) (value r L)
    omega

theorem singled (r : Int → Int) (S : List Int) (x : Int) (hx : x ∈ S) :
    2 * (r x).natAbs ≤ load r S + (value r S).natAbs := by
  induction S with
  | nil => simp at hx
  | cons y L ih =>
    rw [load, value]
    rcases List.mem_cons.mp hx with e | e
    · subst y
      have h := Int.natAbs_sub_le (r x + value r L) (value r L)
      rw [Int.add_sub_cancel] at h
      have := bound r L
      omega
    · have h := Int.natAbs_sub_le (r y + value r L) (r y)
      rw [Int.add_comm (r y) (value r L), Int.add_sub_cancel] at h
      have := ih e
      rw [Int.add_comm (r y) (value r L)]
      omega

theorem residue (r : Int → Int) (d : Int) (S : List Int)
    (h : ∀ x ∈ S, d ∣ x - r x) : d ∣ S.sum - value r S := by
  induction S with
  | nil => exact Int.dvd_zero _
  | cons x L ih =>
    rw [List.sum_cons, value, show x + L.sum - (r x + value r L) =
      (x - r x) + (L.sum - value r L) by omega]
    exact Int.dvd_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem separate (S T : List Int) (d : Int) (r : Int → Int) (x : Int)
    (hx : x ∈ S ++ T) (hr : ∀ y ∈ S ++ T, d ∣ y - r y)
    (hs : load r (S ++ T) < 2 * (r x).natAbs)
    (hd : 2 * (r x).natAbs ≤ d.natAbs) : S.sum ≠ T.sum := by
  intro he
  rw [load_append] at hs
  have div := Int.dvd_sub (residue r d T fun y h => hr y (by simp [h]))
    (residue r d S fun y h => hr y (by simp [h]))
  rw [he, show T.sum - value r T - (T.sum - value r S) =
    value r S - value r T by omega] at div
  have s := bound r S
  have t := bound r T
  have eq : value r S = value r T := by
    by_cases h : value r S - value r T = 0
    · omega
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr div)
    have := Int.natAbs_sub_le (value r S) (value r T)
    omega
  rw [eq] at s
  rcases List.mem_append.mp hx with a | b
  · have u := singled r S x a
    rw [eq] at u
    omega
  · have := singled r T x b
    omega

theorem erase_sum (S : List Int) (x : Int) (h : x ∈ S) :
    S.sum = x + (S.erase x).sum := by
  induction S with
  | nil => simp at h
  | cons y L ih =>
    rw [List.sum_cons]
    by_cases e : y = x
    · subst y; rw [List.erase_cons_head]
    · rw [List.erase_cons_tail (by simpa using e), List.sum_cons]
      have := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      omega

theorem peel {A : Int → Prop} (hp : Peels A) : Independent A := by
  intro S T ns nt asS asT he
  generalize hn : S.length = n
  induction n using Nat.strongRecOn generalizing S T with
  | ind n ih =>
    by_cases both : ∃ x ∈ S, x ∈ T
    · obtain ⟨x, a, b⟩ := both
      have e : (S.erase x).sum = (T.erase x).sum := by
        have := erase_sum S x a
        have := erase_sum T x b
        omega
      have h := ih (S.erase x).length (by rw [List.length_erase_of_mem a]; have := List.length_pos_of_mem a; omega)
        (S.erase x) (T.erase x) (ns.erase x) (nt.erase x) (fun _ z => asS _ (List.mem_of_mem_erase z))
        (fun _ z => asT _ (List.mem_of_mem_erase z)) e rfl
      intro y
      by_cases ey : y = x
      · simp [ey, a, b]
      · simpa only [List.mem_erase_of_ne ey] using h y
    · by_cases emp : S ++ T = []
      · simp at emp; simp [emp]
      have nd : (S ++ T).Nodup := by
        apply List.pairwise_append.mpr
        exact ⟨ns, nt, fun a ha b hb e => both ⟨b, e ▸ ha, hb⟩⟩
      obtain ⟨d,r,x,hx,hr,hs,hd⟩ := hp (S ++ T) nd
        (fun y hy => (List.mem_append.mp hy).elim (asS y) (asT y)) emp
      exact False.elim (separate S T d r x hx hr hs hd he)

#print axioms load_append
#print axioms bound
#print axioms singled
#print axioms residue
#print axioms separate
#print axioms erase_sum
#print axioms peel
end Sidon23
