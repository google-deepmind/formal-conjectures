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
module

public import FormalConjecturesUtil

/-!
# Conjectures associated with A109908

$a(n)$ = greatest prime of the form $k(n-k)-1$, or $0$ if no such prime exists.

*References:*
- [A109908](https://oeis.org/A109908)
-/

@[expose] public section

namespace OeisA109908

/--
$a(n)$ = greatest prime of the form $k(n-k)-1$, or $0$ if no such prime exists.
-/
def a (n : ℕ) : ℕ :=
  (Finset.Icc 1 (n / 2))
  |>.image (fun k => k * (n - k) - 1)
  |>.filter Nat.Prime
  |>.sup id

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 5 := by decide

/--
For every $r \ge 4$, there are infinitely many $n$ for which the first prime
$k(n-k)-1$ occurs at $k=r$. We may also require $n \equiv r \pmod q$.
Thus no fixed initial segment of indices suffices to test positivity of $a(n)$.
-/
@[category API, AMS 11]
theorem infinite_first_prime (r q : ℕ) (hr : 4 ≤ r) (hq : 0 < q) :
    Set.Infinite {n : ℕ | n ≡ r [MOD q] ∧ 0 < a n ∧ r ≤ n / 2 ∧
      (r * (n - r) - 1).Prime ∧ ∀ j, 1 ≤ j → j < r → ¬ (j * (n - j) - 1).Prime} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  let m := (r * r).factorial * q
  have hm : 0 < m := Nat.mul_pos (Nat.factorial_pos _) hq
  have h : 1 ≤ r * m := Nat.mul_pos (by omega) hm
  have hc := (Nat.coprime_self_sub_left h).mpr (Nat.coprime_one_left (r * m))
  obtain ⟨p, hp, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (r * m - 1 + r * m * (N + 2 * r)) (show r * m ≠ 0 by omega) hc
  obtain ⟨t, ht⟩ := hmod.symm.dvd'
  have hlt : N + 2 * r < t := Nat.lt_of_mul_lt_mul_left (a := r * m) (by omega)
  have hmt : t + 1 ≤ m * (t + 1) := by simpa using Nat.mul_le_mul_right (t + 1) hm
  let n := r + m * (t + 1)
  have hrn : r ≤ n / 2 := by unfold n; omega
  have hpr : (r * (n - r) - 1).Prime := by
    rw [show n - r = m * (t + 1) by simp [n], ← Nat.mul_assoc, Nat.mul_succ]
    rwa [show r * m * t + r * m - 1 = p by omega]
  refine ⟨n, ⟨?_, ?_, hrn, hpr, ?_⟩, by unfold n; omega⟩
  · have hd : q ∣ m * (t + 1) := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact (Nat.ModEq.add_left r hd.modEq_zero_nat).trans (by simp [Nat.ModEq])
  · exact Finset.lt_sup_iff.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨r, Finset.mem_Icc.mpr ⟨by omega, hrn⟩, rfl⟩, hpr⟩, hpr.pos⟩
  · intro j hj hjr hjp
    have hlow : r - 1 ≤ j * (r - j) := by
      have he : j * (r - j) = (j - 1 + 1) * (r - j - 1 + 1) := by
        rw [Nat.sub_add_cancel hj, Nat.sub_add_cancel (show 1 ≤ r - j by omega)]
      rw [he, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    let d := j * (r - j) - 1
    have hd : 1 < d := by unfold d; omega
    have hdm : d ∣ m := dvd_mul_of_dvd_left (Nat.dvd_factorial (by omega)
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul hjr.le (Nat.sub_le r j)))) q
    have hx : 0 < j * (m * (t + 1)) := Nat.mul_pos hj (by omega)
    rw [show n - j = r - j + m * (t + 1) by unfold n; omega, Nat.mul_add,
      show j * (r - j) + j * (m * (t + 1)) - 1 = d + j * (m * (t + 1)) by unfold d; omega] at hjp
    have hdv := dvd_add (dvd_refl d) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdm (t + 1)) j)
    rcases hjp.eq_one_or_self_of_dvd d hdv with h | h <;> omega

/--
Conjecture: $a(n) > 0$ for $n > 3$.
-/
@[category research open, AMS 11]
theorem conjecture : ∀ n > 3, a n > 0 := by
  sorry

end OeisA109908
