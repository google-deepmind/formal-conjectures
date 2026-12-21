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

/-! Multiplicities of a cyclic sum cover with a small shift budget. -/
namespace Excess

def sums (p : Nat) (A T : List Nat) : List Nat :=
  A.flatMap fun a => T.map fun t => (a + t) % p

def counts (p : Nat) (S : List Nat) : List Nat :=
  (List.range p).map (fun x => S.count x)

def singles (R : List Nat) := (R.filter (· == 1)).length

def collisions (R : List Nat) := (R.map fun n => n * (n - 1)).sum

theorem length_sums (p : Nat) (A T : List Nat) :
    (sums p A T).length = A.length * T.length := by
  unfold sums
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem total_step (L S : List Nat) (x : Nat) (hd : L.Nodup) (hx : x ∈ L) :
    (L.map (fun y => (x :: S).count y)).sum =
      (L.map (fun y => S.count y)).sum + 1 := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    obtain ⟨hy,hl⟩ := List.nodup_cons.mp hd
    by_cases h : x = y
    · subst y
      have e : L.map (fun z => (x :: S).count z) = L.map (fun z => S.count z) := by
        apply List.map_congr_left
        intro z hz
        have hne : x ≠ z := fun e => hy (e ▸ hz)
        simp [List.count_cons, hne]
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e, List.count_cons, beq_self_eq_true, if_pos rfl]
      omega
    · have hL : x ∈ L := (List.mem_cons.mp hx).resolve_left h
      simp only [List.map_cons, List.sum_cons, ih hl hL]
      simp [List.count_cons, h, Nat.add_assoc]

theorem total_counts (p : Nat) (S : List Nat) (hs : ∀ x ∈ S, x < p) :
    (counts p S).sum = S.length := by
  unfold counts
  induction S with
  | nil =>
    suffices ∀ L : List Nat, (L.map (fun y => ([] : List Nat).count y)).sum = 0 from
      this (List.range p)
    intro L
    induction L with
    | nil => rfl
    | cons y L ih => rw [List.map_cons, List.sum_cons, ih, List.count_nil, Nat.add_zero]
  | cons x S ih =>
    rw [total_step _ _ x (List.nodup_range p) (List.mem_range.mpr (hs x (by simp))),
      ih (fun y hy => hs y (List.mem_cons_of_mem _ hy)), List.length_cons]

theorem bounds (R : List Nat) (M : Nat)
    (hr : ∀ n ∈ R, 0 < n ∧ n ≤ M) :
    2 * R.length ≤ R.sum + singles R ∧
    collisions R + M * R.length ≤ M * R.sum := by
  induction R with
  | nil => simp [singles, collisions]
  | cons n R ih =>
    obtain ⟨hn, hu⟩ := hr n (by simp)
    obtain ⟨hl, hc⟩ := ih (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    constructor
    · unfold singles at *
      by_cases h : n = 1
      · simp [h] at *
        omega
      · simp [h]
        omega
    · have ht : n * (n - 1) + M ≤ M * n := by
        calc
          _ ≤ M * (n - 1) + M := Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _
          _ = M * n := by rw [← Nat.mul_succ, show (n - 1).succ = n by omega]
      unfold collisions at *
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.mul_add]
      omega

theorem budget (k : Nat) : 101 * k / 100 = k + k / 100 := by omega

theorem near_tiling {p : Nat} (hp : 0 < p) (A T : List Nat)
    (hsize : A.length * A.length ≤ p)
    (ht : T.length ≤ A.length + A.length / 100)
    (hc : ∀ x < p, x ∈ sums p A T)
    (M : Nat) (hm : ∀ x < p, (sums p A T).count x ≤ M) :
    let R := counts p (sums p A T)
    2 * p ≤ A.length * T.length + singles R ∧
    99 * p ≤ 100 * singles R ∧
    100 * collisions R ≤ M * p := by
  let R := counts p (sums p A T)
  have he : R.sum = A.length * T.length := by
    refine (total_counts p _ ?_).trans (length_sums p A T)
    intro x hx
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.mod_lt _ hp
  have hl : R.length = p := by simp [R, counts]
  have hr : ∀ n ∈ R, 0 < n ∧ n ≤ M := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    have h := List.mem_range.mp hx
    exact ⟨List.count_pos_iff.mpr (hc x h), hm x h⟩
  have hsmall : 100 * R.sum ≤ 101 * p := by
    rw [he, Nat.mul_left_comm]
    have hb : 100 * T.length ≤ 101 * A.length := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ hb) (by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ hsize)
  obtain ⟨hu, hcol⟩ := bounds R M hr
  rw [hl] at hu hcol
  have hscaled := Nat.mul_le_mul_left M hsmall
  rw [Nat.mul_left_comm M 100, Nat.mul_left_comm M 101] at hscaled
  change 2 * p ≤ A.length * T.length + singles R ∧
    99 * p ≤ 100 * singles R ∧ 100 * collisions R ≤ M * p
  omega

#print axioms length_sums
#print axioms total_step
#print axioms total_counts
#print axioms bounds
#print axioms budget
#print axioms near_tiling
end Excess
