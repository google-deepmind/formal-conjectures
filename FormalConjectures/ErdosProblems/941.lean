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
# Erdős Problem 941

*References:*
- [erdosproblems.com/941](https://www.erdosproblems.com/941)
- [He88] Heath-Brown, D. R., *Ternary quadratic forms and sums of three square-full numbers*.
  (1988), 137--163.
-/

@[expose] public section

open Filter

namespace Erdos941

/-- $n$ is the sum of at most three powerful numbers. -/
def IsSumOfAtMostThreePowerful (n : ℕ) : Prop :=
  ∃ s : List ℕ, s.length ≤ 3 ∧ (∀ x ∈ s, Nat.Powerful x) ∧ s.sum = n

/-- $7 = 4 + 1 + 1 + 1$ needs four powerful summands, so it is not such a sum: the only powerful
numbers up to $7$ are $1$ and $4$ (and $0$). -/
@[category test, AMS 11]
theorem not_isSumOfAtMostThreePowerful_seven : ¬ IsSumOfAtMostThreePowerful 7 := by
  rintro ⟨s, hs, hp, hsum⟩
  have hle : ∀ x ∈ s, x ≤ 7 := fun x hx => hsum ▸ List.le_sum_of_mem hx
  have hmem : ∀ x ∈ s, x = 0 ∨ x = 1 ∨ x = 4 := by
    intro x hx
    have h := hp x hx
    have h7 := hle x hx
    have key : ∀ p, p.Prime → p ∣ x → ¬ p ^ 2 ∣ x → x ≠ 0 → False :=
      fun p hp hd hnd hx => hnd (h p (Nat.mem_primeFactors.2 ⟨hp, hd, hx⟩))
    interval_cases x
    · simp
    · simp
    · exact (key 2 Nat.prime_two dvd_rfl (by decide) (by decide)).elim
    · exact (key 3 Nat.prime_three dvd_rfl (by decide) (by decide)).elim
    · simp
    · exact (key 5 Nat.prime_five dvd_rfl (by decide) (by decide)).elim
    · exact (key 2 Nat.prime_two (by decide) (by decide) (by decide)).elim
    · exact (key 7 (by norm_num) dvd_rfl (by decide) (by decide)).elim
  match s, hs, hmem, hsum with
  | [], _, _, h => simp at h
  | [a], _, h, hsum =>
    rcases h a (by simp) with rfl | rfl | rfl <;> simp at hsum
  | [a, b], _, h, hsum =>
    rcases h a (by simp) with rfl | rfl | rfl <;> rcases h b (by simp) with rfl | rfl | rfl <;>
      simp at hsum
  | [a, b, c], _, h, hsum =>
    rcases h a (by simp) with rfl | rfl | rfl <;> rcases h b (by simp) with rfl | rfl | rfl <;>
      rcases h c (by simp) with rfl | rfl | rfl <;> simp at hsum

/--
Are all large integers the sum of at most three powerful numbers (i.e. if $p\mid n$ then
$p^2\mid n$)?

This was given in 1986 in the Oberwolfach problem book as a problem of Erdős and Ivić. It was
proved by Heath-Brown [He88].

See [1107] for the generalisation to $r$-powerful numbers with $r\geq 3$, and also [940].
-/
@[category research solved, question, AMS 11]
theorem erdos_941 : ∀ᶠ n in atTop, IsSumOfAtMostThreePowerful n := by
  sorry

end Erdos941
