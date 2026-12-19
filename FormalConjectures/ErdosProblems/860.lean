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
# Erdős Problem 860

*References:*
- [erdosproblems.com/860](https://www.erdosproblems.com/860)
- [ErPo80] Erdős, P. and Pomerance, C., *Matching the natural numbers up to $n$ with distinct
  multiples in another interval*. Nederl. Akad. Wetensch. Indag. Math. 42 (1980), 147-161.
  [PDF](https://www.renyi.hu/~p_erdos/1980-13.pdf)
- [Er92c] Erdős, P., *Some of my forgotten problems in number theory*. Hardy-Ramanujan J. 15
  (1992), 34-50. [PDF](https://hrj.episciences.org/125/pdf)
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos860

/-- There are distinct integers $a_1,\ldots,a_{\pi(n)}$ in the open interval $(m,m+L)$ such that
$p_i \mid a_i$ for every $1 \leq i \leq \pi(n)$, where $p_i$ is the $i$th prime. Primes are
indexed from $0$ by `Nat.nth Nat.Prime`, so $p_i$ is `Nat.nth Nat.Prime (i - 1)`. -/
def HasPrimeMultiples (n m L : ℕ) : Prop :=
  ∃ a : Fin (Nat.primeCounting n) → ℕ,
    Function.Injective a ∧ ∀ i, m < a i ∧ a i < m + L ∧ Nat.nth Nat.Prime i.val ∣ a i

/-- $h(n)$: the least $L$ such that for every $m \geq 1$ the open interval $(m,m+L)$ contains
distinct integers $a_1,\ldots,a_{\pi(n)}$ with $p_i \mid a_i$, where $p_i$ is the $i$th prime.

The set of such $L$ is nonempty: $L = n\pi(n)+1$ works, since each $p_i \leq n$ has at least
$\pi(n)$ multiples in $(m,m+L)$, so the $a_i$ can be chosen one by one. So `sInf` is the true
minimum. For $n < 2$ there are no primes and $h(n) = 0$. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {L : ℕ | ∀ m, 1 ≤ m → HasPrimeMultiples n m L}

/-- Any $L$ that works for every $m \geq 1$ is an upper bound for $h(n)$. -/
@[category API, AMS 11]
theorem h_le {n L : ℕ} (hL : ∀ m, 1 ≤ m → HasPrimeMultiples n m L) : h n ≤ L :=
  Nat.sInf_le hL

def erdos_860.answer : ℕ → ℝ := sorry

/--
Let $h(n)$ be such that, for any $m\geq 1$, in the interval $(m,m+h(n))$ there exist distinct
integers $a_i$ for $1\leq i\leq \pi(n)$ such that $p_i\mid a_i$, where $p_i$ denotes the $i$th
prime.

Estimate $h(n)$.
-/
@[category research open, question value, AMS 11]
theorem erdos_860 : (fun n ↦ (h n : ℝ)) =Θ[atTop] erdos_860.answer := by
  sorry

/--
Erdős and Pomerance [ErPo80] proved that
$$h(n) \ll \frac{n^{3/2}}{(\log n)^{1/2}}.$$
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000054"]
theorem erdos_860.variants.erdos_pomerance_upper :
    (fun n : ℕ ↦ (h n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log n) := by
  sorry

/--
Erdős and Selfridge proved $h(n)>(3-o(1))n$.

[ErPo80, (19), p. 159] states this as $\limsup h(n)/n \geq 3$, that is, it holds for infinitely
many $n$. We state that form.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000013"]
theorem erdos_860.variants.erdos_selfridge_lower :
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop, (3 - ε) * n ≤ (h n : ℝ) := by
  intro ε hε
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (9 / ε)
  let D := max D₀ 10
  have hD10 : 10 ≤ D := le_max_right _ _
  have hDε : (9 : ℝ) / D ≤ ε := by
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have hDgt : 9 / ε < (D : ℝ) := lt_of_lt_of_le hD₀ (by exact_mod_cast le_max_left D₀ 10)
    exact (div_le_iff₀ hDpos).mpr (by have := (div_lt_iff₀ hε).mp hDgt; linarith)
  have hd_spec : ∃ d : ℕ, 4 ≤ d ∧ N ≤ d ∧
      9 * D * (2 * d) < Nat.primeCounting (10 * D * d ^ 2) - Nat.primeCounting (D * d ^ 2) := by
    let r := 100 * D + N + 4
    let d := r ^ 2
    let Y := D * d ^ 2
    let X := 10 * Y
    have hr4 : 4 ≤ r := by omega
    have hd4 : 4 ≤ d := by dsimp [d]; nlinarith
    have hdN : N ≤ d := by dsimp [d, r]; nlinarith
    have hY_ge10 : 10 ≤ Y := by dsimp [Y]; nlinarith
    have hX_ge100 : 100 ≤ X := by dsimp [X]; omega
    have hlogX_pos : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hlogY_pos : 0 < Real.log (Y : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
    have hlog_le : ∀ t : ℝ, 0 < t → Real.log t ≤ t := fun t ht => by
      linarith [Real.log_le_sub_one_of_pos ht]
    have hlogX_ub : Real.log (X : ℝ) ≤ 10 * (D : ℝ) + 4 * (r : ℝ) := by
      have hX_eq : (X : ℝ) = (10 * D : ℝ) * (r : ℝ) ^ 4 := by
        simp only [X, Y, d]; push_cast; ring
      rw [hX_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 := hlog_le (10 * D : ℝ) (by positivity)
      have h2 := hlog_le (r : ℝ) (by exact_mod_cast (by omega : 0 < r))
      push_cast; linarith
    have hlogX_le_2Y : Real.log (X : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
      have hX_eq : (X : ℝ) = 10 * (Y : ℝ) := by simp only [X]; push_cast; ring
      have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
      rw [hX_eq, Real.log_mul (by norm_num) hY_pos.ne']
      have : Real.log 10 ≤ Real.log (Y : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hY_ge10)
      linarith
    have hpiX : ((X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1)) / Real.log (X : ℝ) ≤
        (Nat.primeCounting X : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Chebyshev.pi_ge X
    have hpiY : (Nat.primeCounting Y : ℝ) ≤
        8 * (Y : ℝ) * Real.log 2 / Real.log (X : ℝ) + (D : ℝ) * (d : ℝ) := by
      have h1 := Chebyshev.pi_le_log4_mul_div (x := (Y : ℝ)) (by exact_mod_cast (by omega : 1 < Y))
      rw [Nat.floor_natCast] at h1
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      have hlogsqrt : Real.log √(Y : ℝ) = Real.log (Y : ℝ) / 2 := Real.log_sqrt (by positivity)
      have hterm1 : Real.log 4 * (Y : ℝ) / Real.log √(Y : ℝ) ≤
          8 * (Y : ℝ) * Real.log 2 / Real.log (X : ℝ) := by
        rw [hlog4, hlogsqrt]
        have hLHS : 2 * Real.log 2 * (Y : ℝ) / (Real.log (Y : ℝ) / 2) =
            4 * (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ) := by field_simp; ring
        rw [hLHS, div_le_div_iff₀ hlogY_pos hlogX_pos]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        calc 4 * (Y : ℝ) * Real.log 2 * Real.log (X : ℝ)
            ≤ 4 * (Y : ℝ) * Real.log 2 * (2 * Real.log (Y : ℝ)) := by gcongr
          _ = 8 * (Y : ℝ) * Real.log 2 * Real.log (Y : ℝ) := by ring
      have hsqrtY : √(Y : ℝ) ≤ (D : ℝ) * (d : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hY_eq : (Y : ℝ) = (D : ℝ) * (d : ℝ) ^ 2 := by simp only [Y]; push_cast; ring
        have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
        rw [hY_eq, mul_pow]
        nlinarith [sq_nonneg (d : ℝ)]
      linarith
    have hpi_diff : 9 * D * (2 * d) < Nat.primeCounting X - Nat.primeCounting Y := by
      have hlt : ((9 * D * (2 * d) : ℕ) : ℝ) + (Nat.primeCounting Y : ℝ) <
          (Nat.primeCounting X : ℝ) := by
        have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hlogXp1 : Real.log ((X : ℝ) + 1) ≤ 10 * (D : ℝ) + 4 * (r : ℝ) + 1 := by
          have h1 : Real.log ((X : ℝ) + 1) ≤ Real.log (2 * (X : ℝ)) :=
            Real.log_le_log (by positivity) (by exact_mod_cast (by omega : X + 1 ≤ 2 * X))
          have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
          rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
          have h2 : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
          linarith
        have hmain : ((19 * (D : ℝ) * (d : ℝ)) * Real.log (X : ℝ)) <
            2 * (Y : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1) := by
          have hYd : (Y : ℝ) = (D : ℝ) * (r : ℝ) ^ 4 := by simp only [Y, d]; push_cast; ring
          have hd_eq : (d : ℝ) = (r : ℝ) ^ 2 := by simp only [d]; push_cast; ring
          have hDr : 100 * (D : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 100 * D ≤ r)
          have hD10r : (10 : ℝ) ≤ D := by exact_mod_cast hD10
          have hr4r : (4 : ℝ) ≤ r := by exact_mod_cast hr4
          have hr2_pos : (0 : ℝ) ≤ (r : ℝ) ^ 2 := sq_nonneg _
          have hr3_pos : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
          have hLHS : 19 * (D : ℝ) * (d : ℝ) * Real.log (X : ℝ) ≤
              19 * (D : ℝ) * (r : ℝ) ^ 2 * (10 * (D : ℝ) + 4 * (r : ℝ)) := by
            rw [hd_eq]; gcongr
          have h1 : 190 * (D : ℝ) ^ 2 * (r : ℝ) ^ 2 ≤ 2 * (D : ℝ) * (r : ℝ) ^ 3 := by
            calc 190 * (D : ℝ) ^ 2 * (r : ℝ) ^ 2
                = (190 * (D : ℝ)) * ((D : ℝ) * (r : ℝ) ^ 2) := by ring
              _ ≤ (2 * (r : ℝ)) * ((D : ℝ) * (r : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = 2 * (D : ℝ) * (r : ℝ) ^ 3 := by ring
          have h2 : 10 * (D : ℝ) + 4 * (r : ℝ) + 1 ≤ 2 * (D : ℝ) * (r : ℝ) ^ 3 := by
            have h64 : (64 : ℝ) ≤ (r : ℝ) ^ 3 := by
              calc (64 : ℝ) = 4 ^ 3 := by norm_num
                _ ≤ (r : ℝ) ^ 3 := by gcongr
            have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 3 := by
              calc (r : ℝ) = (r : ℝ) * 1 ^ 2 := by ring
                _ ≤ (r : ℝ) * (r : ℝ) ^ 2 := by gcongr; linarith
                _ = (r : ℝ) ^ 3 := by ring
            have h2a : 10 * (D : ℝ) ≤ (D : ℝ) * (r : ℝ) ^ 3 := by
              calc 10 * (D : ℝ) = (D : ℝ) * 10 := by ring
                _ ≤ (D : ℝ) * (r : ℝ) ^ 3 := by gcongr; linarith
            have h2b : 4 * (r : ℝ) + 1 ≤ (D : ℝ) * (r : ℝ) ^ 3 := by
              calc 4 * (r : ℝ) + 1 ≤ 5 * (r : ℝ) := by linarith
                _ ≤ (D : ℝ) * (r : ℝ) ^ 3 := by gcongr; linarith
            linarith
          have h3 : 80 * (D : ℝ) * (r : ℝ) ^ 3 < (D : ℝ) * (r : ℝ) ^ 4 := by
            calc 80 * (D : ℝ) * (r : ℝ) ^ 3
                = (D : ℝ) * (r : ℝ) ^ 3 * 80 := by ring
              _ < (D : ℝ) * (r : ℝ) ^ 3 * (r : ℝ) := by gcongr; linarith
              _ = (D : ℝ) * (r : ℝ) ^ 4 := by ring
          have h4 : (D : ℝ) * (r : ℝ) ^ 4 < 2 * (Y : ℝ) * Real.log 2 := by
            rw [hYd]
            calc (D : ℝ) * (r : ℝ) ^ 4 = (D : ℝ) * (r : ℝ) ^ 4 * 1 := by ring
              _ < (D : ℝ) * (r : ℝ) ^ 4 * (2 * Real.log 2) := by gcongr; linarith
              _ = 2 * ((D : ℝ) * (r : ℝ) ^ 4) * Real.log 2 := by ring
          linarith
        have hdiv : 19 * (D : ℝ) * (d : ℝ) <
            (2 * (Y : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1)) / Real.log (X : ℝ) :=
          (lt_div_iff₀ hlogX_pos).mpr hmain
        have hX10 : (X : ℝ) = 10 * (Y : ℝ) := by simp only [X]; push_cast; ring
        have hsub : ((X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1)) / Real.log (X : ℝ) -
            8 * (Y : ℝ) * Real.log 2 / Real.log (X : ℝ) =
            (2 * (Y : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1)) / Real.log (X : ℝ) := by
          rw [hX10]; ring
        push_cast; linarith
      have hnat : 9 * D * (2 * d) + Nat.primeCounting Y < Nat.primeCounting X := by
        exact_mod_cast hlt
      omega
    exact ⟨d, hd4, hdN, by simpa only [X, Y, mul_assoc] using hpi_diff⟩
  obtain ⟨d, hd4, hdN, hpi_diff⟩ := hd_spec
  let Y := D * d ^ 2
  let X := 10 * D * d ^ 2
  have hex_j : ∃ j ∈ Finset.Ico D (10 * D),
      2 * d < ((Finset.Icc (j * d ^ 2 + 1) ((j + 1) * d ^ 2)).filter Nat.Prime).card := by
    by_contra hno; push Not at hno
    have hsub : (Nat.primesLE X \ Nat.primesLE Y) ⊆
        (Finset.Ico D (10 * D)).biUnion fun j =>
          (Finset.Icc (j * d ^ 2 + 1) ((j + 1) * d ^ 2)).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
      have hp_gt : Y < p := by by_contra h; exact hp.2 ⟨by omega, hp.1.2⟩
      have hd2_pos : 0 < d ^ 2 := by positivity
      let j := (p - 1) / d ^ 2
      refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
      · rw [Finset.mem_Ico]
        refine ⟨?_, ?_⟩
        · exact (Nat.le_div_iff_mul_le hd2_pos).mpr (by dsimp only [Y] at hp_gt; omega)
        · exact (Nat.div_lt_iff_lt_mul hd2_pos).mpr (by
            have : p ≤ 10 * D * d ^ 2 := hp.1.1; omega)
      · rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, ?_⟩, hp.1.2⟩
        · dsimp only [j]; have := Nat.div_mul_le_self (p - 1) (d ^ 2); omega
        · dsimp only [j]; have := Nat.lt_div_mul_add (a := p - 1) hd2_pos
          rw [add_mul, one_mul]; omega
    have hcard_le : (Nat.primesLE X \ Nat.primesLE Y).card ≤ 9 * D * (2 * d) := by
      calc (Nat.primesLE X \ Nat.primesLE Y).card
          ≤ ((Finset.Ico D (10 * D)).biUnion fun j =>
              (Finset.Icc (j * d ^ 2 + 1) ((j + 1) * d ^ 2)).filter Nat.Prime).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ j ∈ Finset.Ico D (10 * D),
              ((Finset.Icc (j * d ^ 2 + 1) ((j + 1) * d ^ 2)).filter Nat.Prime).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.Ico D (10 * D), (2 * d) := Finset.sum_le_sum hno
        _ = 9 * D * (2 * d) := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]; congr 1; omega
    have hYsubX : Nat.primesLE Y ⊆ Nat.primesLE X := fun p hp => by
      rw [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans (by dsimp only [X, Y]; nlinarith), hp.2⟩
    rw [Finset.card_sdiff_of_subset hYsubX, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting] at hcard_le
    dsimp only [X, Y] at hcard_le; omega
  obtain ⟨j, hj, hS_card⟩ := hex_j
  rw [Finset.mem_Ico] at hj
  let S : Finset ℕ := (Finset.Icc (j * d ^ 2 + 1) ((j + 1) * d ^ 2)).filter Nat.Prime
  let k := (j - 2) * d ^ 2 + d * (d - 1) + 1
  let n := k + 3 * d ^ 2
  have hd_le_d2 : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
  have hkd_eq : k + d ^ 2 + d = j * d ^ 2 + 1 := by
    have h1 : d * (d - 1) + d = d ^ 2 := by
      calc d * (d - 1) + d = d * (d - 1 + 1) := by ring
        _ = d * d := by rw [Nat.sub_add_cancel (by omega)]
        _ = d ^ 2 := (sq d).symm
    have h2 : (j - 2) * d ^ 2 + 2 * d ^ 2 = j * d ^ 2 := by
      calc (j - 2) * d ^ 2 + 2 * d ^ 2 = (j - 2 + 2) * d ^ 2 := by ring
        _ = j * d ^ 2 := by rw [Nat.sub_add_cancel (by omega)]
    dsimp only [k]; omega
  have hn_add_d : n + d = (j + 2) * d ^ 2 + 1 := by
    dsimp only [n]; linarith [hkd_eq]
  have hn_ge : N ≤ n := by
    have : (D + 2) * d ^ 2 ≤ (j + 2) * d ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have : d ^ 2 ≤ 2 * d ^ 2 := by omega
    have : d ≤ D * d ^ 2 := by
      calc d ≤ d ^ 2 := hd_le_d2
        _ = 1 * d ^ 2 := (one_mul _).symm
        _ ≤ D * d ^ 2 := Nat.mul_le_mul_right _ (by omega)
    omega
  let L := 3 * k
  let aOff : ℕ → ℕ := fun p => k + d * (d - 1 - (p - (j * d ^ 2 + 1)) / d)
  let bOff : ℕ → ℕ := fun p => 2 * k + 2 * d ^ 2 + (p - (j * d ^ 2 + 1)) % d
  have hba : ∀ p ∈ S, aOff p + p = bOff p ∧ aOff p < p ∧ L < bOff p + p := by
    intro p hp
    have hpI := (Finset.mem_filter.mp hp).1
    rw [Finset.mem_Icc] at hpI
    set q := (p - (j * d ^ 2 + 1)) / d
    set rem := (p - (j * d ^ 2 + 1)) % d
    have hq_lt : q < d := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      have : (j + 1) * d ^ 2 = j * d ^ 2 + d * d := by rw [← sq]; ring
      omega)
    have hdivmod : d * q + rem = p - (j * d ^ 2 + 1) := Nat.div_add_mod _ _
    have hp_eq : p = k + d ^ 2 + d + d * q + rem := by omega
    have hd_sum : d * (d - 1 - q) + d * q + d = d ^ 2 := by
      calc d * (d - 1 - q) + d * q + d = d * (d - 1 - q + q + 1) := by ring
        _ = d * d := by congr 1; omega
        _ = d ^ 2 := (sq d).symm
    refine ⟨?_, ?_, ?_⟩
    · change k + d * (d - 1 - q) + p = 2 * k + 2 * d ^ 2 + rem
      omega
    · change k + d * (d - 1 - q) < p
      have : d * (d - 1 - q) ≤ d * (d - 1) := Nat.mul_le_mul_left d (Nat.sub_le _ _)
      have : d * (d - 1) ≤ d ^ 2 := by
        calc d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le _ _)
          _ = d ^ 2 := (sq d).symm
      omega
    · change 3 * k < 2 * k + 2 * d ^ 2 + rem + p
      omega
  have hcrt : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) →
      ∃ m : ℕ, 1 ≤ m ∧ ∀ p ∈ T, p ∣ m + aOff p := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _; exact ⟨1, le_rfl, by simp⟩
    | @insert q T hq ih =>
      intro hT
      have hqp : q.Prime := hT q (Finset.mem_insert_self q T)
      obtain ⟨m₀, -, hm₀⟩ := ih fun p hp => hT p (Finset.mem_insert_of_mem hp)
      let P := ∏ p ∈ T, p
      have hcop : Nat.Coprime q P :=
        Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hqp (hT p (Finset.mem_insert_of_mem hp))).mpr
            (fun heq => hq (heq ▸ hp))
      let r₁ := (q - aOff q % q) % q
      let sol := Nat.chineseRemainder hcop r₁ (m₀ % P)
      refine ⟨sol.1 + q * P, ?_, ?_⟩
      · have hPpos : 0 < P := Finset.prod_pos fun p hp =>
          (hT p (Finset.mem_insert_of_mem hp)).pos
        have := Nat.mul_pos hqp.pos hPpos; omega
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpT
        · have h1 : sol.1 ≡ r₁ [MOD p] := sol.2.1
          rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod sol.1, Nat.mul_mod_right,
            add_zero, Nat.mod_mod, h1]
          have hmod : aOff p % p < p := Nat.mod_lt _ hqp.pos
          by_cases h0 : aOff p % p = 0
          · simp [r₁, h0]
          · dsimp only [r₁]
            rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega : p - aOff p % p < p),
              Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have hpP : p ∣ P := Finset.dvd_prod_of_mem _ hpT
          have h2 : sol.1 ≡ m₀ % P [MOD P] := sol.2.2
          have h3 : sol.1 ≡ m₀ [MOD P] := h2.trans (Nat.mod_modEq m₀ P)
          have h4 : sol.1 ≡ m₀ [MOD p] := h3.of_dvd hpP
          have h5 : sol.1 + q * P + aOff p ≡ m₀ + aOff p [MOD p] := by
            have hqP : q * P ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpP q)
            simpa using (h4.add hqP).add_right (aOff p)
          exact Nat.dvd_iff_mod_eq_zero.mpr
            (h5.trans (Nat.modEq_zero_iff_dvd.mpr (hm₀ p hpT)))
  obtain ⟨m, hm1, hm_dvd⟩ := hcrt S fun p hp => (Finset.mem_filter.mp hp).2
  have hnot_has : ∀ L' ≤ L, ¬ HasPrimeMultiples n m L' := by
    intro L' hL' ⟨a, hinj, ha⟩
    let A' : Finset ℕ := (Finset.range d).image fun i => m + (k + d * i)
    let B' : Finset ℕ := (Finset.range d).image fun i => m + (2 * k + 2 * d ^ 2 + i)
    have hAB_card : (A' ∪ B').card ≤ 2 * d := by
      calc (A' ∪ B').card ≤ A'.card + B'.card := Finset.card_union_le _ _
        _ ≤ d + d := add_le_add ((Finset.card_image_le).trans (by simp))
            ((Finset.card_image_le).trans (by simp))
        _ = 2 * d := by ring
    let f : ℕ → ℕ := fun p =>
      if h : Nat.primeCounting' p < Nat.primeCounting n then a ⟨Nat.primeCounting' p, h⟩ else 0
    have hf_maps : Set.MapsTo f (S : Set ℕ) ((A' ∪ B' : Finset ℕ) : Set ℕ) := by
      intro p hp
      have hpS : p ∈ S := hp
      have hpp : p.Prime := (Finset.mem_filter.mp hpS).2
      have hpI := (Finset.mem_filter.mp hpS).1
      rw [Finset.mem_Icc] at hpI
      have hpn : p ≤ n := by
        have : (j + 1) * d ^ 2 + d ^ 2 = (j + 2) * d ^ 2 := by ring
        omega
      have hidx : Nat.primeCounting' p < Nat.primeCounting n :=
        Nat.count_strict_mono hpp (by omega)
      have hnth : Nat.nth Nat.Prime (Nat.primeCounting' p) = p := by
        rw [Nat.primeCounting']; exact Nat.nth_count hpp
      have hfx : f p = a ⟨Nat.primeCounting' p, hidx⟩ := dif_pos hidx
      rw [Finset.mem_coe, hfx]
      obtain ⟨hgt, hlt, hdvd⟩ := ha ⟨Nat.primeCounting' p, hidx⟩
      rw [hnth] at hdvd
      obtain ⟨hsum, ha_lt, hb_gt⟩ := hba p hpS
      have hma_dvd : p ∣ m + aOff p := hm_dvd p hpS
      have hmb_dvd : p ∣ m + bOff p := by rw [← hsum, ← add_assoc]; exact dvd_add hma_dvd dvd_rfl
      have hcases : a ⟨Nat.primeCounting' p, hidx⟩ = m + aOff p ∨
          a ⟨Nat.primeCounting' p, hidx⟩ = m + bOff p := by
        set x := a ⟨Nat.primeCounting' p, hidx⟩
        by_contra hne; push Not at hne
        by_cases h1 : x < m + aOff p
        · have : p ∣ (m + aOff p) - x := Nat.dvd_sub hma_dvd hdvd
          have : p ≤ (m + aOff p) - x := Nat.le_of_dvd (by omega) this
          omega
        · by_cases h2 : x < m + bOff p
          · have : p ∣ x - (m + aOff p) := Nat.dvd_sub hdvd hma_dvd
            have : p ≤ x - (m + aOff p) := Nat.le_of_dvd (by omega) this
            omega
          · have : p ∣ x - (m + bOff p) := Nat.dvd_sub hdvd hmb_dvd
            have : p ≤ x - (m + bOff p) := Nat.le_of_dvd (by omega) this
            omega
      rcases hcases with h1 | h2
      · rw [h1]; apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨d - 1 - (p - (j * d ^ 2 + 1)) / d, ?_, rfl⟩
        rw [Finset.mem_range]
        have : d - 1 - (p - (j * d ^ 2 + 1)) / d ≤ d - 1 := Nat.sub_le _ _
        omega
      · rw [h2]; apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(p - (j * d ^ 2 + 1)) % d, ?_, rfl⟩
        rw [Finset.mem_range]; exact Nat.mod_lt _ (by positivity)
    have hf_inj : Set.InjOn f (S : Set ℕ) := by
      intro p hp q hq heq
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2
      have hpI := (Finset.mem_filter.mp hp).1; rw [Finset.mem_Icc] at hpI
      have hqI := (Finset.mem_filter.mp hq).1; rw [Finset.mem_Icc] at hqI
      have hpn : p ≤ n := by
        have : (j + 1) * d ^ 2 + d ^ 2 = (j + 2) * d ^ 2 := by ring
        omega
      have hqn : q ≤ n := by
        have : (j + 1) * d ^ 2 + d ^ 2 = (j + 2) * d ^ 2 := by ring
        omega
      have hidx_p : Nat.primeCounting' p < Nat.primeCounting n :=
        Nat.count_strict_mono hpp (by omega)
      have hidx_q : Nat.primeCounting' q < Nat.primeCounting n :=
        Nat.count_strict_mono hqp (by omega)
      simp only [f, dif_pos hidx_p, dif_pos hidx_q] at heq
      have hfin := hinj heq
      have hpc : Nat.primeCounting' p = Nat.primeCounting' q := congrArg Fin.val hfin
      have hp_eq : Nat.nth Nat.Prime (Nat.primeCounting' p) = p := Nat.nth_count hpp
      have hq_eq : Nat.nth Nat.Prime (Nat.primeCounting' q) = q := Nat.nth_count hqp
      rw [← hp_eq, ← hq_eq, hpc]
    have := Finset.card_le_card_of_injOn f hf_maps hf_inj
    dsimp only [S] at this; omega
  have hne : {L' : ℕ | ∀ m, 1 ≤ m → HasPrimeMultiples n m L'}.Nonempty := by
    let P := ∏ p ∈ Nat.primesLE n, p
    have hPpos : 0 < P := Finset.prod_pos fun p hp => (Nat.mem_primesLE.mp hp).2.pos
    refine ⟨(Nat.primeCounting n + 1) * P, fun m _ => ?_⟩
    refine ⟨fun i => (m / P + i.1 + 1) * P, fun i j hij => ?_, fun i => ?_⟩
    · have := Nat.eq_of_mul_eq_mul_right hPpos hij; exact Fin.ext (by omega)
    · refine ⟨?_, ?_, ?_⟩
      · have := Nat.lt_mul_div_succ m hPpos; nlinarith
      · have := Nat.div_mul_le_self m P; nlinarith [i.2]
      · refine dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ ?_) _
        rw [Nat.mem_primesLE]
        refine ⟨?_, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1⟩
        by_contra hgt; push Not at hgt
        have := i.2
        have h1 : Nat.primeCounting n ≤ Nat.primeCounting' (Nat.nth Nat.Prime i.1) :=
          Nat.monotone_primeCounting' (by omega)
        rw [Nat.primeCounting'_nth_eq] at h1; omega
  have hL_le : L ≤ h n := by
    refine le_csInf hne fun L' hL' => ?_
    by_contra hlt; push Not at hlt
    exact hnot_has L' hlt.le (hL' m hm1)
  refine ⟨n, hn_ge, ?_⟩
  have h9d2 : (9 : ℝ) * (d : ℝ) ^ 2 ≤ ε * (n : ℝ) := by
    have hDn : (D : ℝ) * (d : ℝ) ^ 2 ≤ (n : ℝ) := by
      have h1 : (D + 2) * d ^ 2 ≤ (j + 2) * d ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have h2 : (D + 2) * d ^ 2 = D * d ^ 2 + 2 * d ^ 2 := by ring
      have : D * d ^ 2 ≤ n := by omega
      exact_mod_cast this
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have h9le : (9 : ℝ) ≤ ε * (D : ℝ) := (div_le_iff₀ hDpos).mp hDε
    calc (9 : ℝ) * (d : ℝ) ^ 2 ≤ (ε * (D : ℝ)) * (d : ℝ) ^ 2 := by gcongr
      _ = ε * ((D : ℝ) * (d : ℝ) ^ 2) := by ring
      _ ≤ ε * (n : ℝ) := by gcongr
  have hLn : (L : ℝ) = 3 * (n : ℝ) - 9 * (d : ℝ) ^ 2 := by
    have hEq : (n : ℝ) = (k : ℝ) + 3 * (d : ℝ) ^ 2 := by dsimp [n]; push_cast; ring
    have hL3 : (L : ℝ) = 3 * (k : ℝ) := by dsimp [L]; push_cast; ring
    linarith
  have hLh : (L : ℝ) ≤ (h n : ℝ) := by exact_mod_cast hL_le
  linarith

/--
Ruzsa proved $h(n)/n\to \infty$, as reported in [Er92c, p. 36].
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000018"]
theorem erdos_860.variants.ruzsa :
    Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop atTop := by
  sorry

end Erdos860
