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

/-! A finite search for a shortest list containing a progression for each
positive step through N. Input lists may repeat points. The resulting
length is attained by a list without repetition. -/
namespace APMinimum

def Covers (N k : Nat) (A : List Nat) : Prop :=
  k = 0 ∨ ∀ j ∈ List.range N, ∃ a ∈ A, ∀ i ∈ List.range k, a + i * (j+1) ∈ A

instance (N k : Nat) (A : List Nat) : Decidable (Covers N k A) := by
  unfold Covers
  infer_instance

def active (A : List Nat) (N i : Nat) : Bool :=
  A.any fun a => decide (a ≤ i ∧ i < a + N)

def compress (A : List Nat) (N : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => compress A N i + if active A N i then 1 else 0

theorem bound (A : List Nat) (N x : Nat) :
    compress A N x ≤ A.length * N := by
  induction A with
  | nil =>
    induction x with
    | zero => simp [compress]
    | succ x h => simp [compress, active, show compress [] N x = 0 by simpa using h]
  | cons a A ih =>
    have step : compress (a::A) N x ≤ compress A N x + min (x-a) N := by
      clear ih
      induction x with
      | zero => simp [compress]
      | succ i h =>
        simp only [compress, active, List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at *
        split <;> split <;> try omega
        rename_i e f
        have := e.resolve_right f
        omega
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem preserve (A : List Nat) (N a d : Nat) (ha : a ∈ A) (hd : d ≤ N) :
    compress A N (a+d) = compress A N a + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hit : active A N (a+d) = true :=
      List.any_eq_true.mpr ⟨a,ha,decide_eq_true (by omega)⟩
    rw [← Nat.add_assoc, compress, hit, if_pos rfl, ih (by omega), Nat.add_assoc]

theorem compressed {A : List Nat} {N k : Nat} (hc : Covers N k A) :
    Covers N k (A.map (compress A N)) := by
  rcases hc with h | h
  · exact Or.inl h
  right
  intro j hj
  obtain ⟨a,ha,hi⟩ := h j hj
  refine ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,?_⟩
  intro i hki
  refine List.mem_map.mpr ⟨_,hi i hki,?_⟩
  have hd := List.mem_range.mp hj
  replace hki := List.mem_range.mp hki
  induction i with
  | zero => simp
  | succ i ih =>
    have hmem := hi i (List.mem_range.mpr (by omega))
    rw [Nat.succ_mul, ← Nat.add_assoc, preserve A N _ _ hmem (by omega),
        ih (by omega), Nat.add_assoc]

def candidates (b : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [] :: (List.range (b+1)).flatMap fun x => (candidates b n).map (x :: ·)

theorem included {b n : Nat} (A : List Nat) (len : A.length ≤ n)
    (small : ∀ a ∈ A, a ≤ b) : A ∈ candidates b n := by
  induction n generalizing A with
  | zero =>
    cases A <;> simp_all [candidates]
  | succ n ih =>
    cases A with
    | nil => simp [candidates]
    | cons a A =>
      rw [candidates]
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le (small a (by simp))),
          List.mem_map.mpr ⟨A,ih A (by simpa using len)
            (fun x hx => small x (by simp [hx])),rfl⟩⟩))

def best (N k : Nat) (base : List Nat) : List (List Nat) → List Nat
  | [] => base
  | x :: xs =>
    if Covers N k x ∧ x.length < base.length then best N k x xs
    else best N k base xs

theorem optimal {N k : Nat} {base : List Nat} (hb : Covers N k base)
    (xs : List (List Nat)) :
    Covers N k (best N k base xs) ∧ (best N k base xs).length ≤ base.length ∧
    ∀ x ∈ xs, Covers N k x → (best N k base xs).length ≤ x.length := by
  induction xs generalizing base with
  | nil => simp [best,hb]
  | cons x xs ih =>
    rw [best]
    split
    · rename_i hx
      obtain ⟨c,l,h⟩ := ih hx.1
      refine ⟨c, Nat.le_trans l (Nat.le_of_lt hx.2), ?_⟩
      intro z hz hc
      rcases List.mem_cons.mp hz with rfl | hz
      · exact l
      · exact h z hz hc
    · rename_i hx
      obtain ⟨c,l,h⟩ := ih hb
      refine ⟨c,l,?_⟩
      intro z hz hc
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_trans l (Nat.le_of_not_gt fun e => hx ⟨hc,e⟩)
      · exact h z hz hc

def answer (N k : Nat) : Nat :=
  (best N k (List.range (k*N+1)) (candidates ((k*N+1)*N) (k*N+1))).length

def clean : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ clean xs then clean xs else x :: clean xs

theorem clean_spec (A : List Nat) :
    (clean A).Nodup ∧ (clean A).length ≤ A.length ∧
    ∀ x, x ∈ clean A ↔ x ∈ A := by
  induction A with
  | nil => simp [clean]
  | cons a A h =>
    obtain ⟨nd,len,mem⟩ := h
    rw [clean]
    split
    · rename_i ha
      refine ⟨nd, by simp; omega, ?_⟩
      intro x
      rw [mem,List.mem_cons]
      exact ⟨Or.inr, fun hx => hx.elim (fun e => e.symm ▸ ((mem a).mp ha)) id⟩
    · rename_i ha
      exact ⟨List.nodup_cons.mpr ⟨ha,nd⟩,by simpa using len,by simp [mem]⟩

theorem minimum (N k : Nat) :
    (∃ A : List Nat, A.Nodup ∧ A.length = answer N k ∧ Covers N k A) ∧
    (∀ A : List Nat, Covers N k A → answer N k ≤ A.length) := by
  let base := List.range (k*N+1)
  have hc : Covers N k base := by
    right
    intro j hj
    have e := List.mem_range.mp hj
    refine ⟨0,List.mem_range.mpr (by omega),?_⟩
    intro i hi
    have h := List.mem_range.mp hi
    apply List.mem_range.mpr
    have := Nat.mul_le_mul (Nat.le_of_lt h) (show j+1 ≤ N by omega)
    omega
  let pool := candidates ((k*N+1)*N) (k*N+1)
  let winner := best N k base pool
  obtain ⟨valid,cap,least⟩ := optimal hc pool
  have lower : ∀ A : List Nat, Covers N k A → winner.length ≤ A.length := by
    intro A h
    by_cases small : A.length ≤ k*N+1
    · have hmem : A.map (compress A N) ∈ pool := by
        apply included _ (by simpa)
        intro x hx
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
        exact Nat.le_trans (bound A N y) (Nat.mul_le_mul_right _ small)
      simpa using least _ hmem (compressed h)
    · exact Nat.le_trans cap (by simp [base]; omega)
  obtain ⟨nd,len,mem⟩ := clean_spec winner
  have ok : Covers N k (clean winner) := by
    simpa only [Covers,mem] using (show Covers N k winner from valid)
  exact ⟨⟨clean winner,nd,Nat.le_antisymm len (lower _ ok),ok⟩,lower⟩

#print axioms bound
#print axioms preserve
#print axioms compressed
#print axioms included
#print axioms optimal
#print axioms clean_spec
#print axioms minimum

end APMinimum
