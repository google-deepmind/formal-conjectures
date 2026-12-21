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

/-! Deterministic alteration for hypergraphs of rank at most five. -/
namespace Plane20
variable {α : Type} [DecidableEq α]

def weight (q : Nat) (e : List α) := q ^ (5 - e.length)

def total (q : Nat) (E : List (List α)) := (E.map (weight q)).sum

def clearAt (x : α) (E : List (List α)) := E.filter (fun e => decide (x ∉ e))

def useAt (x : α) (E : List (List α)) := E.map (fun e => e.erase x)

def Valid (E : List (List α)) : Prop :=
  ∀ e ∈ E, e.Nodup ∧ 0 < e.length ∧ e.length ≤ 5

def Avoid (E : List (List α)) (S : List α) : Prop :=
  ∀ e ∈ E, ¬ e ⊆ S

theorem gain (q : Nat) (e : List α) (x : α) (h : x ∈ e) (l : e.length ≤ 5) :
    weight q (e.erase x) = weight q e * q := by
  have pos : 0 < e.length := by
    cases e with
    | nil => simp at h
    | cons => simp
  unfold weight
  rw [List.length_erase_of_mem h, show 5 - (e.length - 1) = (5-e.length)+1 by omega,
    Nat.pow_succ]

theorem balance (q : Nat) (x : α) (E : List (List α)) (h : Valid E) :
    total q (useAt x E) + total q (clearAt x E) * q =
      total q E * q + total q (clearAt x E) := by
  induction E with
  | nil => simp [total, useAt, clearAt]
  | cons e E ih =>
    have step := ih fun f hf => h f (List.mem_cons.mpr (.inr hf))
    by_cases hx : x ∈ e
    · have eq := gain q e x hx (h e (by simp)).2.2
      unfold total useAt clearAt at *
      simp [hx, eq, Nat.add_mul] at *
      omega
    · unfold total useAt clearAt at *
      simp [hx, List.erase_of_not_mem hx, Nat.add_mul] at *
      omega

theorem saved (q : Nat) (x : α) (E : List (List α)) :
    total q (clearAt x E) ≤ total q E := by
  induction E with
  | nil => simp [total, clearAt]
  | cons e E ih =>
    unfold total clearAt at *
    by_cases hx : x ∈ e <;> simp [hx] at * <;> omega

theorem mandatory (q : Nat) (x : α) (E : List (List α)) (e : List α)
    (he : e ∈ E) (hx : x ∈ e) (single : e.length = 1) :
    total q (clearAt x E) + q^4 ≤ total q E := by
  induction E with
  | nil => simp at he
  | cons f E ih =>
    rcases List.mem_cons.mp he with rfl | he
    · have step := saved q x E
      unfold total clearAt at *
      simp [hx, weight, single] at *
      omega
    · have step := ih he
      unfold total clearAt at *
      by_cases h : x ∈ f <;> simp [h] at * <;> omega

theorem recurse (q : Nat) (L : List α) (nd : L.Nodup) (E : List (List α)) (h : Valid E) :
    ∃ S : List α, S.Sublist L ∧ Avoid E S ∧
      L.length * q^4 ≤ S.length * q^5 + total q E := by
  induction L generalizing E with
  | nil =>
    refine ⟨[], .slnil, ?_, by simp⟩
    intro e he hs
    have := (h e he).2.1
    have : e = [] := by simpa using hs
    subst e
    contradiction
  | cons x L ih =>
    by_cases drop : total q (clearAt x E) + q^4 ≤ total q E
    · have vc : Valid (clearAt x E) := by
        intro e he
        exact h e (List.mem_filter.mp he).1
      obtain ⟨S, sub, av, bound⟩ := ih (List.nodup_cons.mp nd).2 (clearAt x E) vc
      have hx : x ∉ S := fun hs => (List.nodup_cons.mp nd).1 (sub.subset hs)
      refine ⟨S, sub.cons x, ?_, ?_⟩
      · intro e he hs
        have no : x ∉ e := fun a => hx (hs a)
        exact av e (List.mem_filter.mpr ⟨he, by simpa⟩) hs
      · rw [List.length_cons, Nat.succ_mul]
        omega
    · have vu : Valid (useAt x E) := by
        intro f hf
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
        obtain ⟨nd, pos, len⟩ := h e he
        refine ⟨nd.erase x, ?_, Nat.le_trans (List.erase_sublist x e).length_le len⟩
        by_cases hx : x ∈ e
        · have neq : e.length ≠ 1 := fun eq => drop (mandatory q x E e he hx eq)
          rw [List.length_erase_of_mem hx]
          omega
        · rwa [List.erase_of_not_mem hx]
      obtain ⟨S, sub, av, bound⟩ := ih (List.nodup_cons.mp nd).2 (useAt x E) vu
      refine ⟨x :: S, sub.cons₂ x, ?_, ?_⟩
      · intro e he hs
        apply av (e.erase x) (List.mem_map.mpr ⟨e, he, rfl⟩)
        intro y hy
        rcases List.mem_cons.mp (hs (List.mem_of_mem_erase hy)) with rfl | hy'
        · exact False.elim ((h e he).1.not_mem_erase hy)
        exact hy'
      · have bal := balance q x E h
        have pos : 0 < q := by
          by_cases hq : q = 0
          · have save := saved q x E
            rw [hq] at save drop
            simp [save] at drop
          omega
        have step := Nat.mul_le_mul_right (q-1) (Nat.le_of_not_ge drop)
        have plus := Nat.add_le_add_right step (total q E + (total q (clearAt x E) + q^4))
        rw [← Nat.add_assoc, ← Nat.mul_succ, show (q-1).succ = q by omega,
          Nat.add_comm (total q E) (total q (clearAt x E) + q^4), ← Nat.add_assoc _ _ (total q E),
          ← Nat.mul_succ, show (q-1).succ = q by omega, Nat.add_mul, ← Nat.pow_succ q 4] at plus
        change _ ≤ _ + q^5 + _ at plus
        rw [List.length_cons, List.length_cons, Nat.succ_mul L.length,
          Nat.succ_mul S.length]
        omega

theorem alteration (q : Nat) (L : List α) (nd : L.Nodup) (E : List (List α))
    (h : ∀ e ∈ E, e.Nodup ∧ e.length = 5) :
    ∃ S : List α, S.Sublist L ∧ Avoid E S ∧
      L.length * q^4 ≤ S.length * q^5 + E.length := by
  have v : Valid E := by
    intro e he
    exact ⟨(h e he).1, by rw [(h e he).2]; decide⟩
  have eq : total q E = E.length := by
    clear v
    induction E with
    | nil => simp [total]
    | cons e E ih =>
      have step := ih fun f hf => h f (List.mem_cons.mpr (.inr hf))
      have w : weight q e = 1 := by simp [weight, (h e (by simp)).2]
      unfold total at *
      rw [List.map_cons, List.sum_cons, step, w, List.length_cons, Nat.add_comm]
  simpa only [eq] using recurse q L nd E v

#print axioms gain
#print axioms balance
#print axioms saved
#print axioms mandatory
#print axioms recurse
#print axioms alteration

end Plane20
