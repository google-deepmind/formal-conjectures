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
Ahmed, Kullmann and Snevily, Appendix A.1 (arXiv:1102.5433).
Bit i denotes the colour at i+1. A set bit in the red mask means red.
All finite reductions are checked by the kernel.
-/
namespace MixedMasks

def starts (mask d : Nat) : Nat → Nat
  | 0 => mask
  | k+1 => starts mask d k &&& (mask >>> ((k+1)*d))

theorem starts_of_run {mask d a : Nat} (k : Nat)
    (h : ∀ i ≤ k, mask.testBit (a+i*d) = true) :
    (starts mask d k).testBit a = true := by
  induction k with
  | zero => simpa [starts] using h 0 (Nat.le_refl _)
  | succ k ih =>
    rw [starts, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm _ a]
    rw [ih (fun i hi => h i (by omega)), h (k+1) (by omega)]
    rfl

def check (mask n k : Nat) : Bool :=
  (List.range (n/k)).all fun i => decide (starts mask (i+1) k = 0)

def blue (n red : Nat) := (2^n-1) ^^^ red

def valid (red n k : Nat) := check red n 2 && check (blue n red) n k

/-- k is the last index of the progression. Indexing begins at zero. -/
def Run (c : Nat → Bool) (n k : Nat) (b : Bool) : Prop :=
  ∃ a d : Nat, 0 < d ∧ a+k*d < n ∧ ∀ i ≤ k, c (a+i*d) = b

theorem exclude {mask n k : Nat} (hk : 0 < k) (v : check mask n k = true) :
    ¬ Run mask.testBit n k true := by
  rintro ⟨a, d, hd, he, h⟩
  have hd' : d ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
  have hz := of_decide_eq_true (List.all_eq_true.mp v (d-1) (List.mem_range.mpr (by omega)))
  rw [Nat.sub_add_cancel hd] at hz
  have hh := starts_of_run k h
  rw [hz] at hh
  simp at hh

def Good (n r : Nat) (c : Nat → Bool) : Prop :=
  ¬ Run c n 2 true ∧ ¬ Run c n (r-1) false

theorem sound {red n k : Nat} (hk : 0 < k) (v : valid red n k = true) :
    Good n (k+1) red.testBit := by
  obtain ⟨hr, hb⟩ := Bool.and_eq_true _ _ |>.mp v
  refine ⟨exclude (by decide) hr, ?_⟩
  rintro ⟨a,d,hd,he,h⟩
  change a+k*d < n at he
  apply exclude hk hb
  refine ⟨a,d,hd,he,?_⟩
  intro i hi
  have hi' : a+i*d < n := by have := Nat.mul_le_mul_right d hi; omega
  simp [blue, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi', h i hi]

def red21 : Nat :=
  0x40050a00020400302080688000100005800402028800010000080040344000080160c002510000200003000802814000100
def red22 : Nat :=
  0x80820010041008a008004101080120002001400200c0001802001400200024008404100080288045004002080840090001000a0010060000c

set_option maxHeartbeats 3000000 in
theorem cert21 : valid red21 415 20 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem cert22 : valid red22 463 21 = true := by decide +kernel

theorem witness21 : Good 415 21 red21.testBit := sound (by decide) cert21
theorem witness22 : Good 463 22 red22.testBit := sound (by decide) cert22

/-- Every colouring contains a forbidden progression. -/
def Forces (n r : Nat) : Prop := ∀ c : Nat → Bool, ¬ Good n r c

theorem lower {n r : Nat} {c : Nat → Bool} (h : Good n r c)
    {m : Nat} (hm : Forces m r) : n+1 ≤ m := by
  by_cases hn : n < m
  · exact hn
  exfalso
  apply hm c
  constructor
  · rintro ⟨a,d,hd,he,ha⟩
    exact h.1 ⟨a,d,hd,by omega,ha⟩
  · rintro ⟨a,d,hd,he,ha⟩
    exact h.2 ⟨a,d,hd,by omega,ha⟩

theorem lower21 {m : Nat} (h : Forces m 21) : 416 ≤ m := lower witness21 h
theorem lower22 {m : Nat} (h : Forces m 22) : 464 ≤ m := lower witness22 h

#print axioms cert21
#print axioms cert22
#print axioms lower21
#print axioms lower22
end MixedMasks
