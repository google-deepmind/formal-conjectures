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
# $a(0) = 1$, $a(n) = a(n-1)a(n-1) + 2$

*References:*
- [A102847](https://oeis.org/A102847)
-/

@[expose] public section

namespace OeisA102847

/-- The primary defining sequence `a`.
$a(0)=1$, $a(n) = a(n-1)^2 + 2$. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => (a n) ^ 2 + 2

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 11 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 123 := by rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 15131 := by rfl

@[category test, AMS 11]
theorem a_5 : a 5 = 228947163 := by rfl

@[category test, AMS 11]
theorem a_6 : a 6 = 52416803445748571 := by rfl

@[category test, AMS 11]
theorem not_prime_a_5 : ¬ (a 5).Prime := by
  have heq : a 5 = 3 * 76315721 := by rw [a_5]
  rw [heq]
  exact Nat.not_prime_mul (by decide) (by decide)

@[category test, AMS 11]
theorem a_7 : a 7 = 2747521283470239265968814548542043 := by rfl

@[category test, AMS 11]
theorem a_8 : a 8 = 7548873203121950871924356140057489033996373873303512592376938613851 := by rfl

/-- The factorizations in the corrected OEIS comment. -/
@[category test, AMS 11]
theorem factorizations :
    a 6 = 19 * 43 * 59 * 313 * 6091 * 570379 ∧
    a 7 = 3 * 353 * 609933336530249 * 4253659619248673 ∧
    a 8 = 41 * 811 ^ 2 * 106693969 * 317171188688357726699 * 8272236925540996054440172449761 := by
  rw [a_6, a_7, a_8]
  decide

def conjecture.answer : ℕ := sorry

/--
Prime for $a(1) = 3$, $a(2) = 11$, $a(4) = 15131$; semiprime for $a(3) = 123 = 3 * 41$,
$a(5) = 228947163 = 3 * 76315721$.
$a(6) = 19 \cdot 43 \cdot 59 \cdot 313 \cdot 6091 \cdot 570379$ has six distinct prime factors.
$a(7) = 3 \cdot 353 \cdot 609933336530249 \cdot 4253659619248673$.
The product previously given for $a(7)$ equals $a(8)$, as corrected by Albert Bereti in OEIS.
When is the next prime in the sequence?
-/
@[category research open, question value, AMS 11]
theorem conjecture : conjecture.answer = sInf {n : ℕ | 4 < n ∧ (a n).Prime} := by
  sorry

/-- If $a(n)$ is prime and $n > 4$, then $n \ge 32$ and $n$ lies in one of six
residue classes. The divisors $3,19,41,43$ recur every $30$ steps. The other
four divisors exclude the exceptional indices $10,14,20,22$ individually.

The bound is due to Albert Bereti (OEIS). For the six residue classes see Shlok Bendkule's
[earlier proof](https://doi.org/10.5281/zenodo.25102078). -/
@[category research solved, AMS 11]
theorem conjecture.variants.prime_index (n : ℕ) (hn : 4 < n) (hp : (a n).Prime) :
    32 ≤ n ∧ n % 30 ∈ ({2, 4, 10, 14, 20, 22} : Finset ℕ) := by
  have hn6 : 6 ≤ n := by
    by_contra! h
    exact not_prime_a_5 ((show n = 5 by omega) ▸ hp)
  let S : Finset ℕ := {2, 4, 10, 14, 20, 22}
  let f (m x : ℕ) := (x ^ 2 + 2) % m
  -- Divisor witnesses for indices 6 through 35. Entries 32 and 34 are unused.
  let d : Fin 30 → ℕ := ![19, 3, 41, 3, 612304337, 3, 19, 3, 182094337, 3, 43, 3, 19, 3,
    7795379, 3, 108099707, 3, 19, 3, 43, 3, 41, 3, 19, 3, 0, 3, 0, 3]
  have cert : ∀ i : Fin 30, (32 ≤ i.val + 6 ∧ (i.val + 6) % 30 ∈ S) ∨
      (1 < d i ∧ d i < 52416803445748571 ∧ (f (d i))^[i.val + 6] 1 = 0 ∧
        ((f (d i))^[30] 0 = 0 ∨ (i.val + 6) % 30 ∈ S)) := by
    unfold S d f
    decide +kernel
  let i : Fin 30 := ⟨(n - 6) % 30, by omega⟩
  let k := (n - 6) / 30
  have he : n = 30 * k + (i.val + 6) := by dsimp [k, i]; omega
  have hr : n % 30 = (i.val + 6) % 30 := by omega
  rw [hr]
  rcases cert i with ⟨h, hs⟩ | ⟨hl, hd, hz, hc⟩
  · exact ⟨by omega, hs⟩
  generalize d i = m at hl hd hz hc
  by_contra h
  have residue (j : ℕ) : a j % m = (f m)^[j] 1 := by
    induction j with
    | zero => exact Nat.mod_eq_of_lt hl
    | succ j ih =>
      rw [a, Function.iterate_succ_apply', ← ih]
      exact (((Nat.mod_modEq (a j) m).pow 2).add_right 2).symm
  have hdiv : m ∣ a n := by
    apply Nat.dvd_of_mod_eq_zero
    rw [residue, he, Function.iterate_add_apply, hz, Function.iterate_mul]
    rcases hc with hcycle | hs
    · exact Function.iterate_fixed hcycle k
    · have hk : k = 0 := by
        by_contra hne
        exact h ⟨by omega, hs⟩
      simp [hk]
  have mono : StrictMono a := strictMono_nat_of_lt_succ fun j ↦ by rw [a]; nlinarith
  have hmin := mono.monotone hn6
  rw [a_6] at hmin
  rcases hp.eq_one_or_self_of_dvd m hdiv with h | h <;> omega

end OeisA102847
