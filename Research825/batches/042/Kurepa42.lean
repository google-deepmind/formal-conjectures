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

namespace Kurepa42

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def left : Nat → Nat
  | 0 => 0
  | n+1 => left n + fac n

def g (n : Nat) := Nat.gcd (fac n) (left n)

theorem chain {m n : Nat} (h : m ≤ n) : fac m ∣ fac n := by
  induction h with
  | refl => exact Nat.dvd_refl _
  | step h ih => exact Nat.dvd_trans ih (Nat.dvd_mul_left _ _)

theorem self {m : Nat} (h : 0 < m) : m ∣ fac m := by
  cases m with
  | zero => omega
  | succ k => exact Nat.dvd_mul_right _ _

theorem stabilize {d m n : Nat} (hd : d ∣ fac m) (h : m ≤ n) :
    left n % d = left m % d := by
  induction h with
  | refl => rfl
  | @step n hn ih =>
    have hdn := Nat.dvd_trans hd (chain hn)
    rw [left, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdn, Nat.add_zero, Nat.mod_mod, ih]

theorem four {n : Nat} (h : 4 ≤ n) : left n % 4 = 2 := by
  rw [stabilize (self (by decide : 0 < 4)) h]
  decide

theorem transport {d m n : Nat} (hd : d ∣ fac m) (h : m ≤ n) :
    d ∣ left n ↔ d ∣ left m := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, stabilize hd h]

theorem projection {m n : Nat} (h : m ≤ n) :
    Nat.gcd (fac m) (left n) = g m := by
  apply Nat.gcd_eq_iff.mpr
  refine ⟨Nat.gcd_dvd_left _ _, (transport (Nat.gcd_dvd_left _ _) h).mpr
    (Nat.gcd_dvd_right _ _), ?_⟩
  exact fun _ ha hb => Nat.dvd_gcd ha ((transport ha h).mp hb)

theorem persists {m n : Nat} (h : m ≤ n) : g m ∣ g n := by
  rw [← projection h]
  exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (chain h)) (Nat.gcd_dvd_right _ _)

theorem jump (n : Nat) : g (n+1) ∣ (n+1) * g n := by
  rw [← projection (Nat.le_succ n), ← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _)
    (Nat.dvd_mul_left _ _))

theorem prefixTest {m n : Nat} (h : m ≤ n) (hm : 2 < m) (hn : g n = 2) :
    g m = 2 ∧ left m % m ≠ 0 := by
  have b := persists h
  rw [hn] at b
  have eq := Nat.dvd_antisymm b (show 2 ∣ g m from persists (by omega : 2 ≤ m))
  refine ⟨eq, fun hz => ?_⟩
  have d : m ∣ g m := Nat.dvd_gcd (self (by omega)) (Nat.dvd_of_mod_eq_zero hz)
  rw [eq] at d
  exact Nat.not_le_of_lt hm (Nat.le_of_dvd (by decide) d)

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

theorem endpoint : g 2048 = 2 := by decide

theorem first2048 (n : Nat) (hn : 2 < n) (h : n ≤ 2048) :
    g n = 2 ∧ left n % n ≠ 0 := prefixTest h hn endpoint

theorem sieve {n N d : Nat} (hn : 2 < n) (hN : g N = 2) (hd : 2 < d)
    (hfac : d ∣ fac N) (hnm : d ∣ n) : left n % n ≠ 0 := by
  cases Nat.le_total n N with
  | inl h => exact (prefixTest h hn hN).2
  | inr h =>
    intro hz
    have dd := Nat.dvd_trans hnm (Nat.dvd_of_mod_eq_zero hz)
    have b : d ∣ g N := Nat.dvd_gcd hfac ((transport hfac h).mp dd)
    rw [hN] at b
    exact Nat.not_le_of_lt hd (Nat.le_of_dvd (by decide) b)

theorem excluded {n : Nat} (hn : 2 < n) (h : 2 < Nat.gcd n (fac 2048)) :
    left n % n ≠ 0 :=
  sieve hn endpoint h (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)

#print axioms chain
#print axioms self
#print axioms stabilize
#print axioms four
#print axioms transport
#print axioms projection
#print axioms persists
#print axioms jump
#print axioms prefixTest
#print axioms endpoint
#print axioms first2048
#print axioms sieve
#print axioms excluded

end Kurepa42
