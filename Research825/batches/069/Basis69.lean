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
namespace Basis69

-- Rows in order of increasing selected good prime from batch 068.
def rows : List Nat :=
  [414456816, 2811225754, 3057232290, 2750315254, 467219687, 3470624593, 2614440451,
   3275320667, 2015867168, 794611804, 2768075692, 2155596389, 2051302925, 1421096891,
   1525639397, 1311189682, 3314356250, 323915011, 3980594301, 195223378, 3509544849,
   2202880621, 1159387824, 2847043746, 3314686347, 566895781, 1466961644, 2973639632,
   1330477011, 1676810419, 2807901344, 3697219204]

def inverse : List Nat :=
  [1554589537, 4106678811, 977245689, 3475857222, 933650348, 3876643340, 1114043620,
   1035609391, 600557283, 737277786, 4282230577, 3410044451, 3311380243, 4183390301,
   2215376579, 326128712, 1992264807, 547598049, 1348668471, 420767024, 2689988259,
   938972230, 1405707731, 262758044, 3803553260, 3651821265, 2696336358, 3431877478,
   2913511371, 1060816805, 2218344214, 1061723906]

def combine : List Nat → Nat → Nat
  | [], _ => 0
  | r :: rs, m => (if m%2=1 then r else 0) ^^^ combine rs (m/2)

set_option maxHeartbeats 1500000 in
theorem certificate :
    inverse.map (combine rows) = (List.range 32).map (fun i => 2^i) := by decide

def dot (c : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, r => dot c k r ^^ (c.testBit k && r.testBit k)

theorem dotZero (c k : Nat) : dot c k 0 = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dot,ih]

theorem dotXor (c k x y : Nat) : dot c k (x ^^^ y) = (dot c k x ^^ dot c k y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dot,ih,Nat.testBit_xor,dot,dot]
    cases c.testBit k <;> cases x.testBit k <;> cases y.testBit k <;>
      cases dot c k x <;> cases dot c k y <;> rfl

theorem dotUnit (c k i : Nat) :
    dot c k (2^i) = if i < k then c.testBit i else false := by
  induction k with
  | zero => simp [dot]
  | succ k ih =>
    rw [dot,ih,Nat.testBit_two_pow]
    by_cases h : i=k
    · subst i; simp
    · have h' : (i < k+1) ↔ i < k := by omega
      simp [h,h']

theorem annihilate (c k : Nat) (rs : List Nat)
    (h : ∀ r ∈ rs, dot c k r = false) (m : Nat) : dot c k (combine rs m) = false := by
  induction rs generalizing m with
  | nil => exact dotZero c k
  | cons r rs ih =>
    have u := h r (by simp)
    have v := ih (fun x hx => h x (by simp [hx])) (m/2)
    rw [combine,dotXor,v,Bool.xor_false]
    split
    · exact u
    · exact dotZero c k

theorem independent (c : Nat) (hc : c < 2^32) (h : ∀ r ∈ rows, dot c 32 r = false) :
    c = 0 := by
  have t : ∀ x ∈ inverse.map (combine rows), dot c 32 x = false := by
    rw [List.forall_mem_map]
    exact fun m _ => annihilate c 32 rows h m
  rw [certificate] at t
  apply Nat.eq_of_testBit_eq
  intro i
  have hx : (0 : Nat).testBit i = false := by simp
  rw [hx]
  by_cases hi : i < 32
  · have u := List.forall_mem_map.mp t i (List.mem_range.mpr hi)
    simpa [dotUnit,hi] using u
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc
      (Nat.pow_le_pow_right (by decide) (by omega)))

def Detected (x : Fin 32 → Int) :=
  ∃ c : Nat, c < 2^32 ∧ (∀ r ∈ rows, dot c 32 r = false) ∧
    ∀ i : Fin 32, c.testBit i.val = decide (x i % 2 = 1)

theorem evenCoefficients {x : Fin 32 → Int} (h : Detected x) (i : Fin 32) :
    x i % 2 = 0 := by
  obtain ⟨c,hc,g,z⟩ := h
  have t := z i
  rw [independent c hc g] at t
  simp at t
  omega

theorem descent (R : (Fin 32 → Int) → Prop)
    (test : ∀ x, R x → Detected x)
    (halve : ∀ x, R x → (∀ i, x i % 2 = 0) → R (fun i => x i / 2))
    (x : Fin 32 → Int) (hx : R x) (i : Fin 32) : x i = 0 := by
  suffices ∀ n : Nat, ∀ y, R y → (y i).natAbs ≤ n → y i = 0 from
    this _ x hx (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro y _ h; omega
  | succ n ih =>
    intro y hy h
    have e := evenCoefficients (test y hy)
    have := e i
    have z := ih _ (halve y hy e) (by change (y i / 2).natAbs ≤ n; omega)
    change y i / 2 = 0 at z
    omega

#print axioms certificate
#print axioms dotZero
#print axioms dotXor
#print axioms dotUnit
#print axioms annihilate
#print axioms independent
#print axioms evenCoefficients
#print axioms descent
end Basis69
