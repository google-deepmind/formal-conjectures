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
public import FormalConjectures.OEIS.«34693»

/-!
# Smallest prime $\equiv 1 \pmod n$

$$a(n) = \min \{p \in \mathbb{P} \mid p \equiv 1 \pmod n\}$$

*References:*
- [A034694](https://oeis.org/A034694)-/

@[expose] public section

namespace OeisA34694

/-- Smallest prime $\equiv 1 \pmod n$. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | Nat.Prime p ∧ n ∣ (p - 1)}

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 2 := IsLeast.csInf_eq <| by decide

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 3 := IsLeast.csInf_eq <| by decide

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 7 := IsLeast.csInf_eq <| by decide

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 5 := IsLeast.csInf_eq <| by decide

/-- Value of the sequence `a` at 5. -/
@[category test, AMS 11]
theorem a_5 : a 5 = 11 := IsLeast.csInf_eq <| by decide

/-- The least multiplier in [A034693](https://oeis.org/A034693) gives the least
prime congruent to $1$ modulo $n$ for every positive $n$. -/
@[category API, AMS 11]
theorem isLeast_mul_add_one {n : ℕ} (hn : 0 < n) :
    IsLeast {p : ℕ | p.Prime ∧ n ∣ (p - 1)} (n * OeisA34693.a n + 1) := by
  have he : ∃ k : ℕ, (k * n + 1).Prime := by
    obtain ⟨p, hp, _, h⟩ := Nat.exists_prime_gt_modEq_one 1 hn.ne'
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hp.pos).mp h.symm
    exact ⟨k, by rwa [mul_comm, ← hk, Nat.sub_add_cancel hp.pos]⟩
  rw [OeisA34693.a, Nat.nth_zero_of_exists he]
  refine ⟨⟨?_, by simp⟩, ?_⟩
  · rw [mul_comm]
    exact Nat.find_spec he
  · rintro p ⟨hp, k, hk⟩
    have h : n * k + 1 = p := by rw [← hk, Nat.sub_add_cancel hp.pos]
    have hmin := Nat.find_min' he (m := k) (by rwa [mul_comm, h])
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left n hmin) 1).trans_eq h

/-- The relation between A034694 and A034693 for positive indices. -/
@[category API, AMS 11]
theorem a_eq_mul_add_one {n : ℕ} (hn : 0 < n) : a n = n * OeisA34693.a n + 1 :=
  (isLeast_mul_add_one hn).csInf_eq

/-- The quadratic bound is equivalent to `OeisA34693.exists_k` at the same modulus. -/
@[category API, AMS 11]
theorem lt_sq_iff_exists_k {n : ℕ} (hn : 1 < n) :
    a n < n ^ 2 ↔ ∃ k < n, (n * k + 1).Prime := by
  have hn' : 0 < n := by omega
  rw [a_eq_mul_add_one hn']
  have hmin := isLeast_mul_add_one hn'
  constructor
  · intro h
    refine ⟨OeisA34693.a n, ?_, hmin.1.1⟩
    exact lt_of_not_ge fun hle ↦ by nlinarith [Nat.mul_le_mul_left n hle]
  · rintro ⟨k, hk, hp⟩
    have hle : n * OeisA34693.a n + 1 ≤ n * k + 1 := hmin.2 ⟨hp, by simp⟩
    apply hle.trans_lt
    nlinarith [Nat.mul_le_mul_left n (Nat.succ_le_of_lt hk)]

/--
"Conjecture: $a(n) < n^2$ for $n > 1$. - _Thomas Ordowski_, Dec 19 2016"-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 1 < n) : a n < n ^ 2 := by
  sorry

end OeisA34694
