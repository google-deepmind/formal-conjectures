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

/-! A score-free reduction and an exact endgame band for Catch-Up. -/
namespace Game35

def best (s : List Nat) (f : Nat → Nat) : Nat :=
  min 2 ((s.map f).foldr max 0)

def full : Nat → List Nat → Nat → Nat → Bool → Nat
  | 0, _, a, b, _ => if a > b then 2 else if b > a then 0 else 1
  | n+1, s, a, b, first =>
    if s = [] then (if a > b then 2 else if b > a then 0 else 1)
    else if a + s.sum < b then 0
    else best s fun x =>
      if first || decide (b ≤ a+x) then 2 - full n (s.erase x) b (a+x) false
      else full n (s.erase x) (a+x) b false

def gap : Nat → List Nat → Nat → Nat
  | 0, _, d => if d = 0 then 1 else 0
  | n+1, s, d =>
    if s = [] then (if d = 0 then 1 else 0)
    else if s.sum < d then 0
    else best s fun x =>
      if d ≤ x then 2 - gap n (s.erase x) (x-d)
      else gap n (s.erase x) (d-x)

theorem reduce (n : Nat) (s : List Nat) (a b : Nat) (first : Bool)
    (h : a ≤ b) (hf : first = true → a = b) :
    full n s a b first = gap n s (b-a) := by
  induction n generalizing s a b first with
  | zero => simp only [full, gap]; (repeat' split) <;> omega
  | succ n ih =>
    simp only [full, gap]
    by_cases hs : s = []
    · rw [if_pos hs, if_pos hs]; (repeat' split) <;> omega
    rw [if_neg hs, if_neg hs]
    by_cases ht : a + s.sum < b
    · rw [if_pos ht, if_pos (show s.sum < b-a by omega)]
    rw [if_neg ht, if_neg (show ¬s.sum < b-a by omega)]
    apply congrArg (best s)
    funext x
    by_cases hx : b ≤ a+x
    · simp only [if_pos (show b-a ≤ x by omega), hx, decide_true, Bool.or_true, if_true]
      rw [ih _ _ _ _ hx (by simp), show a+x-b = x-(b-a) by omega]
    · have hno : first = false := by cases first <;> simp_all <;> omega
      simp only [hno, Bool.false_or, decide_eq_true_eq, if_neg hx,
        if_neg (show ¬b-a ≤ x by omega)]
      rw [ih _ _ _ _ (by omega) (by simp), show b-(a+x) = b-a-x by omega]

theorem sumErase {s : List Nat} {x : Nat} (h : x ∈ s) :
    s.sum = x + (s.erase x).sum := by
  induction s with
  | nil => simp at h
  | cons y s ih =>
    by_cases he : y = x
    · subst y; simp
    rw [List.erase_cons_tail (by simp [he]), List.sum_cons, List.sum_cons]
    have := ih (by simpa [Ne.symm he] using h)
    omega

theorem reach {s : List Nat} {x : Nat} {f : Nat → Nat} (hx : x ∈ s)
    (h : f x = 2) : best s f = 2 := by
  have aux : ∀ l : List Nat, 2 ∈ l → 2 ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      simp only [List.mem_cons, List.foldr_cons]
      rintro (rfl | hl)
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hl) (Nat.le_max_right _ _)
  exact Nat.min_eq_left (aux _ (List.mem_map.mpr ⟨x,hx,h⟩))

theorem topBand (n : Nat) (s : List Nat) (d m : Nat)
    (nd : s.Nodup) (hn : s.length ≤ n) (hm : m ∈ s) (lo : s.sum < d+m) (hi : d < s.sum) :
    gap n s d = 2 := by
  induction n generalizing s d with
  | zero =>
    have : s = [] := by simpa using hn
    simp [this] at hm
  | succ n ih =>
    have hne : s ≠ [] := by intro h; simp [h] at hm
    rw [gap, if_neg hne, if_neg (by omega)]
    by_cases h : ∃ x ∈ s, x ≠ m
    · obtain ⟨x,hx,hxm⟩ := h
      have hm' := (List.mem_erase_of_ne hxm.symm).mpr hm
      have es := sumErase hx
      have es' := sumErase hm'
      apply reach hx
      simp only [if_neg (show ¬d ≤ x by omega)]
      apply ih _ _ (nd.erase x) _ hm' <;> try omega
      rw [List.length_erase_of_mem hx]
      omega
    · apply reach hm
      have hs : s.sum = m := by
        have hzero : s.erase m = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro x hx
          exact h ⟨x, List.mem_of_mem_erase hx, by intro e; subst x; exact nd.not_mem_erase hx⟩
        rw [sumErase hm, hzero]; simp
      simp only [if_pos (show d ≤ m by omega)]
      have es := sumErase hm
      cases n with
      | zero => simp only [gap]; (repeat' split) <;> omega
      | succ k => simp only [gap]; (repeat' split) <;> omega

theorem flatDraw (s : List Nat) (ne : s ≠ []) (f : Nat → Nat)
    (all : ∀ x ∈ s, f x = 1) : best s f = 1 := by
  have aux : ((s.map f).foldr max 0) = 1 := by
    induction s with
    | nil => contradiction
    | cons x s ih =>
      rw [List.map_cons, List.foldr_cons, all x (by simp)]
      by_cases h : s = []
      · subst s; rfl
      rw [ih h (fun y hy => all y (by simp [hy]))]; rfl
  unfold best
  rw [aux]; rfl

theorem exactDraw (n : Nat) (s : List Nat)
    (hn : s.length ≤ n) : gap n s s.sum = 1 := by
  induction n generalizing s with
  | zero =>
    have : s = [] := by simpa using hn
    simp [this, gap]
  | succ n ih =>
    by_cases h : s = []
    · simp [h, gap]
    rw [gap, if_neg h, if_neg (by omega)]
    apply flatDraw _ h
    intro x hx
    have es := sumErase hx
    have eq := ih (s.erase x)
      (by rw [List.length_erase_of_mem hx]; omega)
    simp only
    split
    · rw [show x - s.sum = (s.erase x).sum by omega, eq]
    · rw [show s.sum - x = (s.erase x).sum by omega, eq]

theorem beyond (n : Nat) (s : List Nat) (d : Nat) (h : s.sum < d) :
    gap n s d = 0 := by
  cases n <;> simp only [gap] <;> (repeat' split) <;> omega

theorem strictBoundary : gap 2 [2,3] 2 = 0 ∧ gap 3 [1,2,3] 3 = 2 ∧
    gap 2 [1,2] 1 = 1 := by decide

#print axioms strictBoundary
#print axioms reduce
#print axioms sumErase
#print axioms reach
#print axioms topBand
#print axioms flatDraw
#print axioms exactDraw
#print axioms beyond

end Game35
