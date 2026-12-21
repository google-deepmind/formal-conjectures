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

/-!
A finite optimizer for hereditary constraints.
A universe is supplied as a list, possibly with repetitions.
The returned list contains no repetitions and has greatest possible length.
This is a finite-search theorem, not an asymptotic or structural classification.
-/
namespace GreenSearch
variable {α : Type} [DecidableEq α]

def larger (a b : List α) := if a.length < b.length then b else a

def best (ok : List α → Bool) (chosen : List α) : List α → List α
  | [] => chosen
  | x :: xs =>
    let skip := best ok chosen xs
    if x ∉ chosen ∧ ok (x :: chosen) = true then
      larger skip (best ok (x :: chosen) xs)
    else skip

theorem subset_len {a b : List α} (ha : a.Nodup) (hs : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp ha
    have mem : x ∈ b := hs (by simp)
    have pos : 0 < b.length := List.length_pos_of_mem mem
    have sub : xs ⊆ b.erase x := by
      intro y hy
      have ne : y ≠ x := by rintro rfl; exact hx hy
      exact (List.mem_erase_of_ne ne).mpr (hs (by simp [hy]))
    have bound := ih hxs sub
    rw [List.length_erase_of_mem mem] at bound
    simp only [List.length_cons]
    omega

def Optimal (P : List α → Prop) (u s : List α) : Prop :=
  s.Nodup ∧ s ⊆ u ∧ P s ∧
  ∀ t : List α, t.Nodup → t ⊆ u → P t → t.length ≤ s.length

omit [DecidableEq α] in
private theorem larger_left (a b : List α) : a.length ≤ (larger a b).length := by
  unfold larger
  split <;> omega
omit [DecidableEq α] in
private theorem larger_right (a b : List α) : b.length ≤ (larger a b).length := by
  unfold larger
  split <;> omega

theorem best_sound (ok : List α → Bool) {c : List α}
    (hc : c.Nodup) (valid : ok c = true) (us : List α) :
    (best ok c us).Nodup ∧ best ok c us ⊆ c ++ us ∧ ok (best ok c us) = true := by
  induction us generalizing c with
  | nil => simp [best, hc, valid]
  | cons x xs ih =>
    obtain ⟨hs,subS,vs⟩ := ih hc valid
    have skip : best ok c xs ⊆ c ++ x :: xs := by
      intro y hy
      rcases List.mem_append.mp (subS hy) with h|h
      · exact List.mem_append.mpr (Or.inl h)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr h)))
    simp only [best]
    split
    · next h =>
      obtain ⟨ht,subT,vt⟩ := ih (List.nodup_cons.mpr ⟨h.1,hc⟩) h.2
      have take : best ok (x :: c) xs ⊆ c ++ x :: xs := by
        intro y hy
        have hmem := subT hy
        simp only [List.mem_append, List.mem_cons] at hmem ⊢
        exact hmem.elim (fun h => h.elim (fun e => .inr (.inl e)) .inl)
          (fun h => .inr (.inr h))
      unfold larger
      split
      · exact ⟨ht,take,vt⟩
      · exact ⟨hs,skip,vs⟩
    · exact ⟨hs,skip,vs⟩

theorem best_bound (ok : List α → Bool) (t : List α) (nd : t.Nodup)
    (allowed : ∀ s, s ⊆ t → ok s = true) (c us : List α)
    (cs : c ⊆ t) (ts : t ⊆ c ++ us) :
    t.length ≤ (best ok c us).length := by
  induction us generalizing c with
  | nil =>
    simp only [List.append_nil] at ts
    exact subset_len nd ts
  | cons x xs ih =>
    by_cases h : x ∉ c ∧ x ∈ t
    · have sub : x :: c ⊆ t := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy'
        · exact h.2
        · exact cs hy'
      have inc : t ⊆ (x :: c) ++ xs := by
        intro y hy
        have hy' := ts hy
        simp only [List.mem_append, List.mem_cons] at hy' ⊢
        exact hy'.elim (fun h => .inl (.inr h))
          (fun h => h.elim (fun e => .inl (.inl e)) .inr)
      simp only [best, if_pos (And.intro h.1 (allowed _ sub))]
      exact Nat.le_trans (ih _ sub inc) (larger_right _ _)
    · have inc : t ⊆ c ++ xs := by
        intro y hy
        have hy' := ts hy
        simp only [List.mem_append, List.mem_cons] at hy' ⊢
        rcases hy' with h'|rfl|h'
        · exact Or.inl h'
        · exact Or.inl (Decidable.byContradiction (fun hn => h ⟨hn,hy⟩))
        · exact Or.inr h'
      have bound := ih _ cs inc
      simp only [best]
      split
      · exact Nat.le_trans bound (larger_left _ _)
      · exact bound

theorem optimize (ok : List α → Bool) (P : List α → Prop)
    (characterize : ∀ l, ok l = true ↔ P l)
    (empty : P []) (down : ∀ s t, s ⊆ t → P t → P s) (u : List α) :
    Optimal P u (best ok [] u) := by
  obtain ⟨nd,sub,v⟩ := best_sound ok (List.nodup_nil) ((characterize _).mpr empty) u
  rw [List.nil_append] at sub
  refine ⟨nd,sub,(characterize _).mp v,?_⟩
  intro t hnd ht hp
  exact best_bound _ _ hnd (fun s hs => (characterize _).mpr (down s t hs hp))
    [] u (List.nil_subset _) (by simpa using ht)

def Avoid (a s : List Int) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x + y ∉ a

def avoids (a s : List Int) : Bool :=
  s.all fun x => s.all fun y => decide (x ≠ y → x + y ∉ a)

theorem integer_optimum (a : List Int) :
    Optimal (Avoid a) a (best (avoids a) [] a) := by
  apply optimize
  · intro l; simp only [avoids, List.all_eq_true, decide_eq_true_eq, Avoid]
  · simp [Avoid]
  · intro s t sub ht x hx y hy; exact ht x (sub hx) y (sub hy)

def upperPart (m : Int) (a : List Int) := a.filter fun x => decide (m < 2*x)

theorem upper_part_avoids (m : Int) (a : List Int) (bound : ∀ x ∈ a, x ≤ m) :
    Avoid a (upperPart m a) := by
  intro x hx y hy _ h
  have bx : m < 2*x := of_decide_eq_true (List.mem_filter.mp hx).2
  have by' : m < 2*y := of_decide_eq_true (List.mem_filter.mp hy).2
  have bz := bound (x+y) h
  omega

theorem upper_part_bound (m : Int) (a : List Int)
    (nd : a.Nodup) (bound : ∀ x ∈ a, x ≤ m) :
    (upperPart m a).length ≤ (best (avoids a) [] a).length := by
  apply (integer_optimum a).2.2.2 _ _ _ (upper_part_avoids m a bound)
  · exact nd.sublist (List.filter_sublist a)
  · exact fun _ h => (List.mem_filter.mp h).1

def ProductFree (mul : α → α → α) (s : List α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, mul x y ∉ s

def prodTest (mul : α → α → α) (s : List α) : Bool :=
  s.all fun x => s.all fun y => decide (mul x y ∉ s)

theorem product_free_optimum (mul : α → α → α) (u : List α) :
    Optimal (ProductFree mul) u (best (prodTest mul) [] u) := by
  apply optimize
  · intro l; simp only [prodTest, List.all_eq_true, decide_eq_true_eq, ProductFree]
  · simp [ProductFree]
  · intro s t sub ht x hx y hy h; exact ht x (sub hx) y (sub hy) (sub h)

def Distinct4 (x y z w : Nat) : Prop :=
  x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w

instance (x y z w : Nat) : Decidable (Distinct4 x y z w) := by
  unfold Distinct4; infer_instance

theorem distinct4_iff (x y z w : Nat) : Distinct4 x y z w ↔ [x,y,z,w].Nodup := by
  simp [Distinct4, List.nodup_cons, and_assoc]

def SolutionFree (s : List Nat) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ w ∈ s, [x,y,z,w].Nodup → x + 3*y ≠ 2*z + 2*w

def solTest (s : List Nat) : Bool :=
  s.all fun x => s.all fun y => s.all fun z => s.all fun w =>
    decide (Distinct4 x y z w → x + 3*y ≠ 2*z + 2*w)

theorem solution_free_optimum (n : Nat) :
    Optimal SolutionFree (List.range' 1 n) (best solTest [] (List.range' 1 n)) := by
  apply optimize
  · intro l; simp only [solTest, List.all_eq_true, decide_eq_true_eq, distinct4_iff, SolutionFree]
  · simp [SolutionFree]
  · intro s t sub ht x hx y hy z hz w hw
    exact ht x (sub hx) y (sub hy) z (sub hz) w (sub hw)

theorem interval_spec (n x : Nat) : x ∈ List.range' 1 n ↔ 1 ≤ x ∧ x ≤ n := by
  simp only [List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i,hi,e⟩; omega
  · intro h; exact ⟨x - 1, by omega, by omega⟩

end GreenSearch
#print axioms GreenSearch.integer_optimum
#print axioms GreenSearch.upper_part_bound
#print axioms GreenSearch.product_free_optimum
#print axioms GreenSearch.solution_free_optimum
#print axioms GreenSearch.interval_spec

namespace GreenSearch

def segment (start len : Nat) : List Int :=
  (List.range' start len).map (fun i : Nat => (i : Int))

theorem segment_mem (start len : Nat) (x : Int) :
    x ∈ segment start len ↔ (start : Int) ≤ x ∧ x < (start : Int) + len := by
  simp only [segment, List.mem_map, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i,⟨j,hj,hij⟩,hi⟩; omega
  · intro h
    exact ⟨x.toNat,⟨x.toNat - start, by omega, by omega⟩,by omega⟩

theorem segment_nd (a n : Nat) : (segment a n).Nodup := by
  unfold segment List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ (List.nodup_range' a n)
  intros; omega

theorem segment_len (a n : Nat) : (segment a n).length = n := by
  simp [segment]

theorem interval_exact (n : Nat) (hn : 0 < n) :
    (best (avoids (segment 1 n)) [] (segment 1 n)).length = n / 2 + 1 := by
  obtain ⟨nd,sub,v,maximal⟩ := integer_optimum (segment 1 n)
  let s := best (avoids (segment 1 n)) [] (segment 1 n)
  have st : ∀ x ∈ s, (1 : Int) ≤ x ∧ x ≤ n := by
    intro x h
    have := (segment_mem 1 n x).mp (sub h)
    omega
  apply Nat.le_antisymm
  · by_cases low : ∃ x ∈ s, 2*x ≤ n
    · obtain ⟨x,hx,lowx⟩ := low
      have sub' : s ⊆ x :: segment (n - n/2 + 1) (n/2) := by
        intro y hy
        by_cases e : y = x
        · exact List.mem_cons.mpr (.inl e)
        have hne := v x hx y hy (Ne.symm e)
        have hmx := st x hx
        have hmy := st y hy
        rw [segment_mem] at hne
        apply List.mem_cons.mpr
        exact .inr ((segment_mem _ _ _).mpr (by omega))
      have h := subset_len nd sub'
      rwa [List.length_cons,segment_len] at h
    · have sub' : s ⊆ segment (n - n/2) (n/2+1) := by
        intro x hx
        have h := st x hx
        have gt : ¬ 2*x ≤ n := fun le => low ⟨x,hx,le⟩
        exact (segment_mem _ _ _).mpr (by omega)
      have h := subset_len nd sub'
      rwa [segment_len] at h
  · let t := segment (n - n/2) (n/2+1)
    have sub' : t ⊆ segment 1 n := by
      intro x hx
      have h := (segment_mem _ _ _).mp hx
      exact (segment_mem _ _ _).mpr (by omega)
    have free : Avoid (segment 1 n) t := by
      intro x hx y hy d bad
      have hx' := (segment_mem _ _ _).mp hx
      have hy' := (segment_mem _ _ _).mp hy
      have bad' := (segment_mem _ _ _).mp bad
      omega
    have bound := maximal t (segment_nd _ _) sub' free
    unfold t at bound
    rwa [segment_len] at bound

end GreenSearch
#print axioms GreenSearch.interval_exact
