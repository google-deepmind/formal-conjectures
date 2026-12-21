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

/-! Hitting intervals on chains with an adaptive budget. -/
namespace Net21
variable {α β : Type}

structure Chain (α β : Type) where
  n : Nat
  point : Nat → α
  count : β → Nat
  weight : Nat

def Regular (H : β → α → Prop) (Q : Nat) (c : Chain α β) : Prop :=
  0 < c.weight ∧ Q*c.n ≤ c.weight*c.weight ∧
  ∀ r, ∃ a : Nat, a+c.count r ≤ c.n ∧
    ∀ i, a ≤ i → i < a+c.count r → H r (c.point i)

def step (k W w : Nat) := (k*w-1)/W + 1

def marks (c : Chain α β) (t : Nat) :=
  (List.range (c.n/t)).map fun j => c.point ((j+1)*t-1)

theorem ceil_step (k W w : Nat) (hk : 0 < k) (hw : 0 < w) (hW : 0 < W) :
    (step k W w - 1)*W < k*w ∧ k*w ≤ step k W w * W := by
  have pos := Nat.mul_pos hk hw
  have l := Nat.div_mul_le_self (k*w-1) W
  have u := (Nat.div_lt_iff_lt_mul hW).mp (Nat.lt_succ_self ((k*w-1)/W))
  rw [Nat.succ_eq_add_one] at u
  unfold step
  rw [Nat.add_sub_cancel]
  omega

theorem interval (H : β → α → Prop) (Q : Nat) (c : Chain α β)
    (hc : Regular H Q c) (r : β) (t : Nat) (pos : 0 < t) (rich : t ≤ c.count r) :
    ∃ x ∈ marks c t, H r x := by
  obtain ⟨a, h, block⟩ := hc.2.2 r
  let j := a/t
  have l : a < (j+1)*t := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have u : (j+1)*t ≤ a+t := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self a t) _
  have bound : j+1 ≤ c.n/t := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  refine ⟨c.point ((j+1)*t-1), List.mem_map.mpr ⟨j, List.mem_range.mpr bound, rfl⟩, ?_⟩
  exact block _ (by omega) (by omega)

theorem budget (H : β → α → Prop) (Q : Nat) (c : Chain α β)
    (hc : Regular H Q c) (k W : Nat) (hk : 0 < k) (hW : 0 < W) :
    Q*k*(marks c (step k W c.weight)).length ≤ W*c.weight := by
  let t := step k W c.weight
  have h := (ceil_step k W c.weight hk hc.1 hW).2
  simp only [marks, List.length_map, List.length_range]
  apply Nat.le_of_mul_le_mul_left _ hc.1
  calc
    c.weight * (Q*k*(c.n/t)) = Q*((k*c.weight)*(c.n/t)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ Q*((t*W)*(c.n/t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ = W * (Q*(t*(c.n/t))) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ W * (Q*c.n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
    _ ≤ W * (c.weight*c.weight) := Nat.mul_le_mul_left _ hc.2.1
    _ = c.weight * (W*c.weight) := Nat.mul_left_comm _ _ _

def mass (L : List (Chain α β)) := (L.map Chain.weight).sum

def total (L : List (Chain α β)) (r : β) := (L.map (fun c => c.count r)).sum

def net (L : List (Chain α β)) (k W : Nat) :=
  L.flatMap (fun c => marks c (step k W c.weight))

theorem size (H : β → α → Prop) (Q : Nat) (L : List (Chain α β))
    (ok : ∀ c ∈ L, Regular H Q c) (k W : Nat) (hk : 0 < k) (hW : 0 < W) :
    Q*k*(net L k W).length ≤ W*mass L := by
  induction L with
  | nil => simp [net]
  | cons c L ih =>
    have left := budget H Q c (ok c (by simp)) k W hk hW
    have right := ih fun b hb => ok b (List.mem_cons.mpr (.inr hb))
    unfold net mass at *
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      Nat.mul_add, Nat.mul_add W]
    exact Nat.add_le_add left right

theorem missed (H : β → α → Prop) (Q : Nat) (L : List (Chain α β))
    (ok : ∀ c ∈ L, Regular H Q c) (k W : Nat) (hk : 0 < k) (hW : 0 < W)
    (r : β) (none : ∀ x ∈ net L k W, ¬ H r x) :
    total L r * W + L.length ≤ k*mass L := by
  induction L with
  | nil => simp [total, mass]
  | cons c L ih =>
    have hc := ok c (by simp)
    have h := (ceil_step k W c.weight hk hc.1 hW).1
    have small : c.count r ≤ step k W c.weight - 1 := by
      by_cases rich : step k W c.weight ≤ c.count r
      · obtain ⟨x, hx, hr⟩ := interval H Q c hc r _ (Nat.succ_pos _) rich
        exact False.elim (none x (List.mem_flatMap.mpr ⟨c, by simp, hx⟩) hr)
      omega
    have left := Nat.mul_le_mul_right W small
    have right := ih (fun b hb => ok b (List.mem_cons.mpr (.inr hb)))
      (fun x hx => none x (List.mem_append.mpr (.inr hx)))
    unfold total mass at *
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add k, List.length_cons]
    omega

theorem hit (H : β → α → Prop) (Q : Nat) (L : List (Chain α β))
    (ok : ∀ c ∈ L, Regular H Q c) (k : Nat) (hk : 0 < k) (hW : 0 < mass L) :
    Q*k*(net L k (mass L)).length ≤ mass L * mass L ∧
      ∀ r, k ≤ total L r → ∃ x ∈ net L k (mass L), H r x := by
  refine ⟨size H Q L ok k _ hk hW, ?_⟩
  intro r hr
  apply Classical.byContradiction
  intro h
  have bad := missed H Q L ok k (mass L) hk hW r
    (fun x hx hh => h ⟨x, hx, hh⟩)
  have lo := Nat.mul_le_mul_right (mass L) hr
  have ne : 0 < L.length := by
    cases L with
    | nil => simp [mass] at hW
    | cons => simp
  omega

#print axioms ceil_step
#print axioms interval
#print axioms budget
#print axioms size
#print axioms missed
#print axioms hit
end Net21
