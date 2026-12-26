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
# Erdős Problem 460

*References:*
- [erdosproblems.com/460](https://www.erdosproblems.com/460)
- [Er77c] Erdős, Paul, *Problems and results on combinatorial number theory. III*.
  Number theory day (1977), 43–72, p. 64.
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial
  number theory*. Monographies de L'Enseignement Mathematique (1980), p. 91.
-/

@[expose] public section

namespace Erdos460

/-- Selected values through candidate t, including zero when `includeZero` is true. -/
def greedyPrefix (includeZero : Bool) (n : ℕ) : ℕ → Finset ℕ
  | 0 => if includeZero then {0} else ∅
  | t + 1 =>
      let s := greedyPrefix includeZero n t
      if t + 1 = 1 ∨ ∀ b ∈ s, Nat.Coprime (n - (t + 1)) (n - b)
      then insert (t + 1) s else s

/-- Exactly the positive selected values strictly below n. -/
def selected (includeZero : Bool) (n : ℕ) : Finset ℕ :=
  (greedyPrefix includeZero n (n - 1)).filter (fun a => 0 < a ∧ a < n)

/-- The original subsum condition, including primes equal to a. -/
def Proper (n a : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ p ≤ a ∧ p ∣ n - a

/-- No prime at most a divides n-a; this handles n-a=1 correctly. -/
def Rough (n a : ℕ) : Prop := ¬ Proper n a

noncomputable def totalSum (includeZero : Bool) (n : ℕ) : ℝ :=
  ∑ a ∈ selected includeZero n, (1 : ℝ) / (a : ℝ)

noncomputable def properSum (includeZero : Bool) (n : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (selected includeZero n).filter (Proper n), (1 : ℝ) / (a : ℝ)

noncomputable def roughSum (includeZero : Bool) (n : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (selected includeZero n).filter (Rough n), (1 : ℝ) / (a : ℝ)

/--
Let $a_0=0$ and $a_1=1$, and in general define $a_k$ to be the least integer
$>a_{k-1}$ for which $(n-a_k,n-a_i)=1$ for all $0\leq i<k$. Does
$$\sum_{0<a_i<n}\frac{1}{a_i}\to \infty$$
as $n\to \infty$?

The finite scan records the positive selected values below $n$. The prescribed
$a_1=1$ is inserted unconditionally; subsequent candidates must pass the gcd tests.
-/
@[category research open, AMS 11, question]
theorem erdos_460.parts.i : Filter.Tendsto (totalSum true) Filter.atTop Filter.atTop := by sorry

/-- Does the sum restricted to those $a_i$ for which $n-a_i$ is divisible by some
prime $\leq a_i$ tend to infinity as $n\to\infty$?

The answer is no. Sven Hardy Benson's registered Lean proof gives arbitrarily late
values at most $B$ for every $B > 42$. -/
@[category research solved, AMS 11, question,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000019&version=1"]
theorem erdos_460.parts.ii :
    ¬ Filter.Tendsto (properSum true) Filter.atTop Filter.atTop := by sorry

/-- Does the complementary reciprocal subsum tend to infinity as $n\to\infty$? -/
@[category research open, AMS 11, question]
theorem erdos_460.parts.iii : Filter.Tendsto (roughSum true) Filter.atTop Filter.atTop := by sorry

/-- The formulation in [ErGr80] omits the gcd test against $a_0$. Does its truncated
reciprocal sum tend to infinity as $n\to\infty$? -/
@[category research open, AMS 11, question]
theorem erdos_460.variants.erdos_graham : Filter.Tendsto (totalSum false) Filter.atTop Filter.atTop := by sorry

/-- In the formulation of [ErGr80] without the zero test, does the sum over
$0 < a_i < n$ for which some prime $p \leq a_i$ divides $n-a_i$ tend to infinity? -/
@[category research open, AMS 11, question]
theorem erdos_460.variants.erdos_graham_proper :
    Filter.Tendsto (properSum false) Filter.atTop Filter.atTop := by
  sorry

/-- Both scans select every rough candidate. A common prime divisor of $n-a$
and $n-b$ for an earlier $b$ would divide $a-b$, hence be at most $a$. -/
@[category API, AMS 11]
theorem mem_greedyPrefix_of_rough (includeZero : Bool) {n a t : ℕ}
    (ha : 0 < a) (han : a < n) (hr : Rough n a) (hat : a ≤ t) :
    a ∈ greedyPrefix includeZero n t := by
  have bound : ∀ u : ℕ, ∀ b ∈ greedyPrefix includeZero n u, b ≤ u := by
    intro u
    induction u with
    | zero =>
      intro b hb
      cases includeZero <;> simp [greedyPrefix] at hb
      omega
    | succ u ih =>
      intro b hb
      simp only [greedyPrefix] at hb
      split at hb
      · rcases Finset.mem_insert.mp hb with rfl | h
        · exact le_rfl
        · exact Nat.le_succ_of_le (ih b h)
      · exact Nat.le_succ_of_le (ih b hb)
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [greedyPrefix]
    split
    · apply Finset.mem_insert.mpr
      by_cases he : a = t + 1
      · exact Or.inl he
      · exact Or.inr (ih (by omega))
    · rename_i h
      by_cases he : a = t + 1
      · subst a
        exfalso
        apply h
        right
        intro b hb
        have hbt := bound t b hb
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
        have h₁ := dvd_trans hd (Nat.gcd_dvd_left _ _)
        have h₂ := dvd_trans hd (Nat.gcd_dvd_right _ _)
        have hle := Nat.le_of_dvd (by omega) (Nat.dvd_sub h₂ h₁)
        exact hr ⟨p, hp, by omega, h₁⟩
      · exact ih (by omega)

/-- The complementary subsum in [ErGr80] is exactly the sum in part (iii). -/
@[category API, AMS 11]
theorem roughSum_eq (n : ℕ) : roughSum false n = roughSum true n := by
  classical
  unfold roughSum
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [selected, Finset.mem_filter]
  constructor <;> rintro ⟨⟨_, ha, han⟩, hr⟩ <;>
    exact ⟨⟨mem_greedyPrefix_of_rough _ ha han hr (by omega), ha, han⟩, hr⟩

/-- At $n=6$, testing against zero selects only $1$ and $5$. -/
@[category test, AMS 11]
theorem selected_six : selected true 6 = {1, 5} := by decide

/-- Omitting the zero test also selects $2$ and $3$ at $n=6$. -/
@[category test, AMS 11]
theorem selected_six_variant : selected false 6 = {1, 2, 3, 5} := by decide

end Erdos460
