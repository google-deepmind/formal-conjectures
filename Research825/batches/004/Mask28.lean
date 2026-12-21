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
import MixedMasks

/- Ahmed, Kullmann and Snevily, Appendix A.1 of arXiv:1102.5433.
Bit i encodes red at position i+1. -/
namespace Mask28
open MixedMasks

def red28 : Nat :=
  0x80004002008010000014200800800010000005080200006800200042000100080010440000808a60008400400010140080002021144004000080000028400000434001000200000800400082200006045300140002100000800040010000a000004008000000

set_option maxHeartbeats 6000000 in
theorem cert28 : valid red28 826 27 = true := by decide +kernel
theorem witness28 : Good 826 28 red28.testBit := sound (by decide) cert28
theorem lower28 {m : Nat} (h : Forces m 28) : 827 ≤ m := lower witness28 h

#print axioms cert28
#print axioms witness28
#print axioms lower28

/-- In every admissible 28-term window, some red point turns blue
after shifting by p or 2p. The window itself can have any positive step. -/
theorem breakShift {n : Nat} {c : Nat → Bool} (h : Good n 28 c)
    {a d p : Nat} (hd : 0 < d) (hp : 0 < p) (fit : a + 27*d + 2*p < n) :
    ∃ i ≤ 27, c (a+i*d) = true ∧
      (c (a+i*d+p) = false ∨ c (a+i*d+2*p) = false) := by
  apply Classical.byContradiction
  intro hn
  apply h.2
  refine ⟨a,d,hd,by omega,?_⟩
  intro i hi
  change i ≤ 27 at hi
  cases e : c (a+i*d) with
  | false => rfl
  | true =>
    exfalso
    cases f : c (a+i*d+p) with
    | false => exact hn ⟨i,hi,e,Or.inl f⟩
    | true =>
      cases g : c (a+i*d+2*p) with
      | false => exact hn ⟨i,hi,e,Or.inr g⟩
      | true =>
        have le := Nat.mul_le_mul_right d hi
        apply h.1
        refine ⟨a+i*d,p,hp,by omega,?_⟩
        intro j hj
        have cases3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases cases3 with rfl | rfl | rfl
        · simpa only [Nat.zero_mul, Nat.add_zero] using e
        · simpa only [Nat.one_mul] using f
        · exact g

#print axioms breakShift
end Mask28
