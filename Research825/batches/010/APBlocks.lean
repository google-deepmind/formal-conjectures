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
import APMinimum

/-! Digit products and block estimates for the list minimum. -/
namespace APMinimum

theorem mono_steps {M N : Nat} (h : M ≤ N) (k : Nat) :
    answer M k ≤ answer N k := by
  obtain ⟨A, _, e, hc⟩ := (minimum N k).1
  rw [← e]
  apply (minimum M k).2
  rcases hc with h0 | hN
  · exact Or.inl h0
  exact Or.inr fun j hj => hN j (List.mem_range.mpr (Nat.lt_of_lt_of_le
    (List.mem_range.mp hj) h))

theorem digit {M k : Nat} {A : List Nat} (hc : Covers M k A)
    (hM : 0 < M) (hk : k ≠ 0) {d : Nat} (hd : d ≤ M) :
    ∃ a ∈ A, ∀ i ∈ List.range k, a + i*d ∈ A := by
  have h := hc.resolve_left hk
  cases d with
  | zero =>
    obtain ⟨a, ha, _⟩ := h 0 (List.mem_range.mpr hM)
    exact ⟨a, ha, by simp [ha]⟩
  | succ d => exact h d (List.mem_range.mpr hd)

def digitSet (b : Nat) (A B : List Nat) : List Nat :=
  A.flatMap fun a => B.map fun t => a + b*t

theorem digit_length (b : Nat) (A B : List Nat) :
    (digitSet b A B).length = A.length * B.length := by
  unfold digitSet
  induction A with
  | nil => simp
  | cons a A ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
      ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem digit_cover {M N k : Nat} {A B : List Nat} (hM : 0 < M) (hN : 0 < N)
    (hA : Covers M k A) (hB : Covers N k B) :
    Covers ((M+1)*(N+1)-1) k (digitSet (M+1) A B) := by
  by_cases hk : k = 0
  · exact Or.inl hk
  right
  intro j hj
  have hj' := List.mem_range.mp hj
  let r := (j+1) % (M+1)
  let q := (j+1) / (M+1)
  have hr : r ≤ M := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  have hq : q ≤ N := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [Nat.mul_comm]
    change j+1 < (M+1)*(N+1)
    omega
  have split : r + (M+1)*q = j+1 := Nat.mod_add_div _ _
  obtain ⟨a, ha, ha'⟩ := digit hA hM hk hr
  obtain ⟨t, ht, ht'⟩ := digit hB hN hk hq
  refine ⟨a+(M+1)*t, List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨t, ht, rfl⟩⟩, ?_⟩
  intro i hi
  refine List.mem_flatMap.mpr ⟨_, ha' i hi, List.mem_map.mpr ⟨_, ht' i hi, ?_⟩⟩
  rw [Nat.mul_add (M+1) t, Nat.mul_left_comm (M+1) i, ← split, Nat.mul_add i r]
  omega

theorem digit_bound {M N : Nat} (hM : 0 < M) (hN : 0 < N) (k : Nat) :
    answer ((M+1)*(N+1)-1) k ≤ answer M k * answer N k := by
  obtain ⟨A, _, ea, hA⟩ := (minimum M k).1
  obtain ⟨B, _, eb, hB⟩ := (minimum N k).1
  have h := (minimum _ _).2 _ (digit_cover hM hN hA hB)
  rwa [digit_length, ea, eb] at h

theorem dyadic {M : Nat} (hM : 0 < M) (k : Nat) :
    answer (2*M+1) k ≤ k * answer M k := by
  have one : answer 1 k ≤ k := by
    have hc : Covers 1 k (List.range k) := by
      by_cases hk : k = 0
      · exact Or.inl hk
      right
      intro j hj
      have := List.mem_range.mp hj
      have ej : j = 0 := by omega
      exact ⟨0, List.mem_range.mpr (by omega), fun i hi => by simpa [ej] using hi⟩
    simpa using (minimum 1 k).2 _ hc
  have h := digit_bound (show 0 < 1 by decide) hM k
  rw [show (1+1)*(M+1)-1 = 2*M+1 by omega] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ one)

theorem power_bound {M : Nat} (hM : 0 < M) (k r : Nat) :
    answer ((M+1)^r-1) k ≤ (answer M k)^r := by
  induction r with
  | zero =>
    have hc : Covers 0 k [] := Or.inr (by simp)
    simpa using Nat.le_trans ((minimum 0 k).2 [] hc) (show ([] : List Nat).length ≤ 1 by decide)
  | succ r ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hp : 0 < (M+1)^(r+1)-1 := by
        rw [Nat.pow_succ]
        have := Nat.mul_le_mul_right (M+1) (show 1 ≤ (M+1)^r from Nat.pow_pos (by omega))
        rw [Nat.one_mul] at this
        omega
      have h := digit_bound hp hM k
      rw [Nat.sub_add_cancel (by omega : 1 ≤ (M+1)^(r+1))] at h
      rw [Nat.pow_succ (M+1) (r+1), Nat.pow_succ (answer M k) (r+1)]
      exact Nat.le_trans h (Nat.mul_le_mul_right _ ih)

#print axioms power_bound
#print axioms mono_steps
#print axioms digit
#print axioms digit_length
#print axioms digit_cover
#print axioms digit_bound
#print axioms dyadic
end APMinimum
