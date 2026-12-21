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

/-! Digit product of the three-color cyclic example of Deng, Tidor and Zhao
(arXiv:2307.06914, immediately following Theorem 1.8). Row 011. -/
namespace Cyclic22

def base (x : Nat) : Nat :=
  [0,2,2,2,1,1,0,1,2,1,0,2,0,1,0,0,2,2,2,1,2,2][x % 22]?.getD 0

def check (x d : Nat) : Bool :=
  !(base x == base (x + 3*d) && base (x+d) == base (x+2*d))

set_option maxHeartbeats 3000000 in
theorem cyclic :
    (List.range 22).all (fun x => (List.range 21).all (fun i => check x (i+1))) = true := by
  decide +kernel

theorem base_lt (x : Nat) : base x < 3 := by
  have h : (List.range 22).all (fun y => decide (base y < 3)) = true := by decide +kernel
  have a := List.all_eq_true.mp h (x%22) (List.mem_range.mpr (by omega))
  simpa [base, Nat.mod_mod] using a

theorem base_separation (x d : Nat) (ha : base x = base (x+3*d))
    (hb : base (x+d) = base (x+2*d)) : d % 22 = 0 := by
  by_cases hd : d % 22 = 0
  · exact hd
  have a := List.all_eq_true.mp cyclic (x%22) (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a (d%22 - 1) (List.mem_range.mpr (by omega))
  rw [show d%22 - 1 + 1 = d%22 by omega] at b
  have hm (y z : Nat) (h : y%22 = z%22) : base y = base z := by unfold base; rw [h]
  unfold check at b
  rw [hm (x%22) x (by omega), hm (x%22+3*(d%22)) (x+3*d) (by omega),
    hm (x%22+d%22) (x+d) (by omega), hm (x%22+2*(d%22)) (x+2*d) (by omega)] at b
  simp [ha, hb] at b

def digits : Nat → Nat → Nat
  | 0, _ => 0
  | s+1, x => base x + 3 * digits s (x/22)

theorem digits_lt (s x : Nat) : digits s x < 3^s := by
  induction s generalizing x with
  | zero => simp [digits]
  | succ s ih =>
    rw [digits, Nat.pow_succ]
    have := ih (x/22)
    have := base_lt x
    omega

theorem digits_separate (s x d : Nat) (hd : 0 < d) (hlt : d < 22^s) :
    ¬ (digits s x = digits s (x+3*d) ∧ digits s (x+d) = digits s (x+2*d)) := by
  induction s generalizing x d with
  | zero => simp at hlt; omega
  | succ s ih =>
    rintro ⟨ha,hb⟩
    rw [digits,digits] at ha hb
    have split (p q u v : Nat) (h : base p + 3*u = base q + 3*v) :
        base p = base q ∧ u = v := by
      have := base_lt p
      have := base_lt q
      omega
    obtain ⟨a, a'⟩ := split _ _ _ _ ha
    obtain ⟨b, b'⟩ := split _ _ _ _ hb
    have h := base_separation x d a b
    rw [Nat.pow_succ] at hlt
    rw [show (x+3*d)/22 = x/22+3*(d/22) by omega] at a'
    rw [show (x+d)/22 = x/22+d/22 by omega,
        show (x+2*d)/22 = x/22+2*(d/22) by omega] at b'
    exact ih (x/22) (d/22) (by omega) (by omega) ⟨a', b'⟩

def color (s x : Nat) : Fin (3^s) := ⟨digits s x, digits_lt s x⟩

theorem interval (s N : Nat) (hN : N ≤ 22^s) :
    ∃ χ : Nat → Fin (3^s), ∀ n d : Nat, 1 ≤ n → 1 ≤ d → n + 3*d ≤ N →
      ¬ (χ n = χ (n+3*d) ∧ χ (n+d) = χ (n+2*d)) := by
  refine ⟨color s, ?_⟩
  rintro n d hn hd ht ⟨a,b⟩
  exact digits_separate s n d hd (by omega) ⟨congrArg Fin.val a, congrArg Fin.val b⟩

#print axioms cyclic
#print axioms interval

end Cyclic22
