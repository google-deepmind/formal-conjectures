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
# Kummer's conjecture on the relative class number

*References:*
- E. E. Kummer, *Mémoire sur la théorie des nombres complexes composés de racines de l'unité et
  de nombres entiers*, J. Math. Pures Appl. **16** (1851), 377–498.
- A. Granville, *On the size of the first factor of the class number of a cyclotomic field*,
  Invent. Math. **100** (1990), 321–338.
- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer, 1997, §11.5.
-/

@[expose] public section

open NumberField CyclotomicField IsCyclotomicExtension Filter Topology

namespace KummerRelativeClassNumber

/--
The relative class number (first factor of the class number) $h_p^- = h(\mathbb{Q}(\zeta_p)) /
h(\mathbb{Q}(\zeta_p)^+)$ of the $p$-th cyclotomic field $\mathbb{Q}(\zeta_p)$, viewed in
$\mathbb{R}$.
-/
noncomputable def relativeClassNumber (p : ℕ+) : ℝ :=
  (classNumber (CyclotomicField p ℚ) : ℝ) /
    (classNumber (maximalRealSubfield (CyclotomicField p ℚ)) : ℝ)

/--
Kummer's asymptotic estimate $G(p) = 2p \left(\frac{p}{4\pi^2}\right)^{(p-1)/4}$ for the
relative class number $h_p^-$ of the $p$-th cyclotomic field $\mathbb{Q}(\zeta_p)$.
-/
noncomputable def kummerEstimate (p : ℕ+) : ℝ :=
  2 * (p : ℝ) * ((p : ℝ) / (4 * Real.pi ^ 2)) ^ (((p : ℝ) - 1) / 4)

/--
**Kummer's conjecture on the relative class number** (Kummer, 1851).

Does the ratio $h_p^- / G(p)$ tend to $1$ as $p \to \infty$ through odd primes, where $h_p^-$ is
the relative class number of $\mathbb{Q}(\zeta_p)$ and
$G(p) = 2p \left(\frac{p}{4\pi^2}\right)^{(p-1)/4}$?

Kummer (1851) conjectured that the limit is $1$. Granville (1990) showed that if both the
Elliott–Halberstam conjecture and the Hardy–Littlewood prime $k$-tuples conjecture hold, then
the limit does not exist (in fact $h_p^- / G(p)$ is unbounded above and gets arbitrarily close to
$0$). The question remains open.
-/
@[category research open, AMS 11]
theorem kummer_relative_class_number_conjecture :
    Tendsto (fun p : ℕ+ => relativeClassNumber p / kummerEstimate p)
      (atTop ⊓ Filter.principal {p : ℕ+ | p.Prime ∧ Odd (p : ℕ)}) (𝓝 1) := by
  sorry

/--
There are infinitely many odd primes in $\mathbb{N}^+$, so the filter along which the limit in
Kummer's conjecture is taken is non-trivial (`NeBot`).
-/
@[category test, AMS 11]
theorem oddPrimes_atTop_neBot :
    (atTop ⊓ Filter.principal {p : ℕ+ | p.Prime ∧ Odd (p : ℕ)}).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  rw [Filter.mem_atTop_sets] at hs
  obtain ⟨a, ha⟩ := hs
  obtain ⟨q, hqa, hq⟩ := Nat.exists_infinite_primes (max (a : ℕ) 3)
  have hqpos : 0 < q := lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) hqa)
  let p : ℕ+ := ⟨q, hqpos⟩
  refine ⟨p, ha p ?_, hq, ?_⟩
  · exact show (a : ℕ) ≤ q from le_trans (le_max_left (a : ℕ) 3) hqa
  · have hq3 : 3 ≤ q := le_trans (le_max_right (a : ℕ) 3) hqa
    exact hq.odd_of_ne_two (by omega)

/--
Kummer's estimate $G(p)$ is strictly positive for every $p \in \mathbb{N}^+$, so the ratio
$h_p^- / G(p)$ never divides by zero.
-/
@[category test, AMS 11]
theorem kummerEstimate_pos (p : ℕ+) : 0 < kummerEstimate p := by
  unfold kummerEstimate
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.pos
  have hden : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have hbase : (0 : ℝ) < (p : ℝ) / (4 * Real.pi ^ 2) := div_pos hp hden
  have hpow : (0 : ℝ) < ((p : ℝ) / (4 * Real.pi ^ 2)) ^ (((p : ℝ) - 1) / 4) :=
    Real.rpow_pos_of_pos hbase _
  positivity

/--
The relative class number $h_p^-$ is strictly positive for every $p \in \mathbb{N}^+$.
-/
@[category test, AMS 11]
theorem relativeClassNumber_pos (p : ℕ+) : 0 < relativeClassNumber p := by
  unfold relativeClassNumber
  have h1 : 0 < classNumber (CyclotomicField p ℚ) := Fintype.card_pos
  have h2 : 0 < classNumber (maximalRealSubfield (CyclotomicField p ℚ)) := Fintype.card_pos
  positivity

/--
At $p = 5$, $(p - 1)/4 = 1$, so Kummer's estimate simplifies to $G(5) = 25 / (2\pi^2)$.
-/
@[category test, AMS 11]
theorem kummerEstimate_five : kummerEstimate 5 = 25 / (2 * Real.pi ^ 2) := by
  unfold kummerEstimate
  have hexp : (((5 : ℕ+) : ℝ) - 1) / 4 = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity
  push_cast
  field_simp [hpi]
  ring

/--
Kummer's estimate $G(p)$ diverges to $+\infty$ as $p \to \infty$.
-/
@[category test, AMS 11]
theorem kummerEstimate_tendsto_atTop : Tendsto kummerEstimate atTop atTop := by
  refine tendsto_atTop.mpr (fun B => ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt (max B 40)
  refine Filter.eventually_atTop.mpr ⟨⟨N + 1, Nat.succ_pos N⟩, fun p hp => ?_⟩
  have hpN : (N + 1 : ℕ) ≤ (p : ℕ) := hp
  have hp_real : (40 : ℝ) < (p : ℝ) := by
    have h40 : (40 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right B 40) hN
    have hNp : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hpN)
    linarith
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hden_lt : 4 * Real.pi ^ 2 < 40 := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hbase_ge : (1 : ℝ) ≤ (p : ℝ) / (4 * Real.pi ^ 2) := by
    rw [one_le_div (by positivity)]
    linarith
  have hexp_nonneg : (0 : ℝ) ≤ ((p : ℝ) - 1) / 4 := by linarith
  have hpow_ge : (1 : ℝ) ≤ ((p : ℝ) / (4 * Real.pi ^ 2)) ^ (((p : ℝ) - 1) / 4) :=
    Real.one_le_rpow hbase_ge hexp_nonneg
  have hBp : B < (p : ℝ) := by
    have hBN : B < (N : ℝ) := lt_of_le_of_lt (le_max_left B 40) hN
    have hNp : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hpN)
    linarith
  unfold kummerEstimate
  nlinarith

end KummerRelativeClassNumber
