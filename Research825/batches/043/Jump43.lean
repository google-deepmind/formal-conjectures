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

namespace Jump43

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def left : Nat → Nat
  | 0 => 0
  | n+1 => left n + fac n

def g (n : Nat) := Nat.gcd (fac n) (left n)
def a (n : Nat) := fac n / g n
def b (n : Nat) := left n / g n + a n
def J (n : Nat) := Nat.gcd (n+1) (b n)

theorem pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem gpos (n : Nat) : 0 < g n := Nat.gcd_pos_of_pos_left _ (pos n)

theorem splitF (n : Nat) : g n * a n = fac n :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem splitL (n : Nat) : g n * b n = left (n+1) := by
  rw [b, Nat.mul_add, splitF, left]
  exact congrArg (· + fac n) (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _))

theorem reduced (n : Nat) : Nat.gcd (a n) (b n) = 1 := by
  have h := Nat.gcd_add_mul_self (a n) (left n / g n) 1
  rw [Nat.one_mul] at h
  rw [b, h]
  exact (Nat.gcd_div (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).trans
    (Nat.div_self (gpos n))

theorem removeFactor {r s : Nat} (h : Nat.gcd s r = 1) (k : Nat) :
    Nat.gcd (k * s) r = Nat.gcd k r := by
  apply Nat.dvd_antisymm _ (Nat.gcd_dvd_gcd_mul_right _ _ _)
  have t := Nat.gcd_mul_dvd_mul_gcd r k s
  rw [Nat.gcd_comm r s, h, Nat.mul_one, Nat.gcd_comm r k, Nat.gcd_comm] at t
  exact t

theorem exactJump (n : Nat) : g (n+1) = g n * J n := by
  have f : fac (n+1) = g n * ((n+1)*a n) := by
    rw [fac, Nat.mul_left_comm, splitF]
  change Nat.gcd (fac (n+1)) (left (n+1)) = _
  rw [f, ← splitL n, Nat.gcd_mul_left, removeFactor (reduced n)]
  rfl

theorem powers (p e n : Nat) :
    p^e ∣ g (n+1) / g n ↔ p^e ∣ n+1 ∧ p^e ∣ b n := by
  rw [exactJump, Nat.mul_div_cancel_left _ (gpos n), J, Nat.dvd_gcd_iff]

theorem saturation {d n : Nat} (hd : d ∣ J n) (e : Nat) (he : d^e ∣ fac n) :
    d^e ∣ g n := by
  have unit : Nat.gcd (a n) d = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← reduced n]
    exact Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.dvd_trans hd (Nat.gcd_dvd_right _ _))
  have u : Nat.gcd (a n) (d^e) = 1 := by
    clear he
    induction e with
    | zero => simp
    | succ i ih =>
      rw [Nat.pow_succ, Nat.gcd_comm, removeFactor (by rw [Nat.gcd_comm, unit] : Nat.gcd d (a n) = 1),
        Nat.gcd_comm, ih]
  rw [← splitF n, Nat.gcd_eq_right_iff_dvd, removeFactor u] at he
  exact Nat.gcd_eq_right_iff_dvd.mpr he

theorem dividesFactorial {d n : Nat} (hd : 0 < d) (hn : d ≤ n) : d ∣ fac n := by
  induction hn with
  | refl =>
    cases d with
    | zero => omega
    | succ k => exact Nat.dvd_mul_right _ _
  | step h ih => exact Nat.dvd_trans ih (Nat.dvd_mul_left _ _)

theorem noProper {n d : Nat} (hn : 4 ≤ n) (hg : g n = 2) (hd : d ∣ J n) :
    d = 1 ∨ d = n + 1 := by
  have dv := Nat.dvd_trans hd (show J n ∣ n+1 from Nat.gcd_dvd_left _ _)
  have hp := Nat.pos_of_dvd_of_pos dv (Nat.succ_pos n)
  have hl := Nat.le_of_dvd (Nat.succ_pos n) dv
  by_cases h : d ≤ n
  · have hf := dividesFactorial hp h
    have hu := saturation hd 1 (by simpa using hf)
    rw [hg, Nat.pow_one] at hu
    have hb := Nat.le_of_dvd (by decide : 0 < 2) hu
    by_cases ht : d = 2
    · subst d
      have hh := saturation hd 2 (dividesFactorial (by decide) hn)
      rw [hg] at hh
      exact False.elim ((by decide : ¬(2^2 ∣ (2 : Nat))) hh)
    · omega
  · omega

theorem firstRise {n : Nat} (hn : 4 ≤ n) (hg : g n = 2) (hr : g (n+1) ≠ 2) :
    g (n+1) = 2 * (n+1) ∧ (n+1) ∣ left (n+1) ∧
    ∀ d, d ∣ n+1 → d = 1 ∨ d = n+1 := by
  have eq := exactJump n
  rw [hg] at eq
  have j := noProper hn hg (Nat.dvd_refl (J n))
  cases j with
  | inl h => rw [h, Nat.mul_one] at eq
             exact False.elim (hr eq)
  | inr h =>
    rw [h] at eq
    have dv : n+1 ∣ g (n+1) := eq.symm ▸ Nat.dvd_mul_left (n+1) 2
    refine ⟨eq, Nat.dvd_trans dv (Nat.gcd_dvd_right _ _), ?_⟩
    exact fun d hd => noProper hn hg (by rw [h]; exact hd)

#print axioms dividesFactorial
#print axioms noProper
#print axioms firstRise
#print axioms pos
#print axioms gpos
#print axioms splitF
#print axioms splitL
#print axioms reduced
#print axioms removeFactor
#print axioms exactJump
#print axioms powers
#print axioms saturation

end Jump43
