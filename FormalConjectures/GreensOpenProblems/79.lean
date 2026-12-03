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
# Ben Green's Open Problem 79

How quickly does the symmetric random walk on a fixed number of independent uniform elements of
the alternating group mix?

*References:*
- [Ben Green, *100 Open Problems*, Problem 79 and comments, pp. 37–38](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.79).
- [J. D. Dixon, *Asymptotics of generating the symmetric and alternating groups*](https://doi.org/10.37236/1953).
- [H. Helfgott, Á. Seress and A. Żuk, *Random generators of the symmetric group:
  diameter, mixing time and spectral gap*](https://arxiv.org/abs/1311.6742).
-/

@[expose] public section

open Filter
open scoped Topology Pointwise

namespace Green79

/-- The alternating group on $n$ letters. -/
abbrev Alt (n : ℕ) := ↥(alternatingGroup (Fin n))

variable {n : ℕ} {k : ℕ+}

/-- Evaluate one signed letter. The two signs have separate indices even for an involution. -/
def letter (x : Fin k → Alt n) (a : Fin k × Bool) : Alt n :=
  if a.2 then x a.1 else (x a.1)⁻¹

/-- One step of the walk by right multiplication, written as an average over predecessors. -/
noncomputable def stepDist (x : Fin k → Alt n) (p : Alt n → ℝ) (g : Alt n) : ℝ :=
  (∑ a : Fin k × Bool, p (g * (letter x a)⁻¹)) / (2 * (k : ℕ))

/-- The law at time $t$, starting at the identity, with one signed letter chosen at each step. -/
noncomputable def walkDist (x : Fin k → Alt n) : ℕ → Alt n → ℝ
  | 0, g => if g = 1 then 1 else 0
  | t + 1, g => stepDist x (walkDist x t) g

/-- Total variation distance from the uniform law on the entire alternating group. -/
noncomputable def tvDist (x : Fin k → Alt n) (t : ℕ) : ℝ :=
  (∑ g, |walkDist x t g - 1 / (Fintype.card (Alt n) : ℝ)|) / 2

open scoped Classical in
/-- The uniform proportion of ordered $k$-tuples satisfying $P$. -/
noncomputable def tupleProb (n : ℕ) (k : ℕ+) (P : (Fin k → Alt n) → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / Fintype.card (Fin k → Alt n)

/-- With high probability the walk reaches TV distance $1/4$ by time $C n \log n$.
The constant can depend on the fixed tuple length. -/
def MixesRapidly (k : ℕ+) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Tendsto (fun n : ℕ ↦ tupleProb n k fun x ↦
    ∃ t : ℕ, (t : ℝ) ≤ C * n * Real.log n ∧ tvDist x t ≤ 1 / 4) atTop (𝓝 1)

/-- Does some fixed $k \ge 2$ give mixing in $O(n \log n)$ steps with high probability?
Green singles out $k=2$ as a possible strengthening. A single element generates only a cyclic
subgroup, and $A_n$ is noncyclic for $n \ge 4$. -/
@[category research open, question, AMS 20 60]
theorem green_79 : ∃ k : ℕ+, 2 ≤ k ∧ MixesRapidly k := by
  sorry

/-- Does the same mixing bound hold for every fixed $k \ge 2$, including pairs? -/
@[category research open, question, AMS 20 60]
theorem green_79.variants.all_fixed : ∀ k : ℕ+, 2 ≤ k → MixesRapidly k := by
  sorry

/-- For fixed $k \ge 2$, the proportion of tuples generating $A_n$ tends to one (Dixon). -/
@[category research solved, AMS 20 60]
theorem green_79.variants.random_generation (k : ℕ+) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ tupleProb n k fun x ↦ Subgroup.closure (Set.range x) = ⊤)
      atTop (𝓝 1) := by
  sorry

/-- Every time marginal is nonnegative. -/
@[category API, AMS 20 60]
theorem walkDist_nonneg (x : Fin k → Alt n) (t : ℕ) (g : Alt n) : 0 ≤ walkDist x t g := by
  induction t generalizing g with
  | zero => simp only [walkDist]; split <;> norm_num
  | succ t ih =>
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ ih _) (by positivity)

/-- Right translation permutes the group, so the walk preserves total mass. -/
@[category API, AMS 20 60]
theorem sum_walkDist (x : Fin k → Alt n) (t : ℕ) : ∑ g, walkDist x t g = 1 := by
  induction t with
  | zero => simp [walkDist]
  | succ t ih =>
    simp only [walkDist, stepDist, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have h (a : Fin k × Bool) : (∑ g, walkDist x t (g * (letter x a)⁻¹)) = 1 :=
      (Equiv.sum_comp (Equiv.mulRight (letter x a)⁻¹) (walkDist x t)).trans ih
    simp [h, mul_comm, k.ne_zero]

/-- The initial point mass has distance $1-1/|A_n|$ from the uniform law. -/
@[category API, AMS 20 60]
theorem tvDist_zero (x : Fin k → Alt n) : tvDist x 0 = 1 - 1 / (Fintype.card (Alt n) : ℝ) := by
  let u : ℝ := 1 / Fintype.card (Alt n)
  have hN : 1 ≤ (Fintype.card (Alt n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hu : u ≤ 1 := (div_le_one (by positivity)).2 hN
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have h (g : Alt n) : |walkDist x 0 g - u| = (if g = 1 then 1 - 2 * u else 0) + u := by
    by_cases hg : g = 1
    · simp [walkDist, hg, abs_of_nonneg (sub_nonneg.mpr hu)]
      ring
    · simp [walkDist, hg, abs_of_nonneg hu0]
  change (∑ g, |walkDist x 0 g - u|) / 2 = 1 - u
  have hNu : (Fintype.card (Alt n) : ℝ) * u = 1 := by
    rw [show u = (Fintype.card (Alt n) : ℝ)⁻¹ from one_div _]
    exact mul_inv_cancel₀ (by positivity)
  simp [h, Finset.sum_add_distrib, hNu]
  ring

/-- If the walk is supported on $s$, its TV distance is at least the uniform mass outside $s$. -/
@[category API, AMS 20 60]
theorem tvDist_support_bound (x : Fin k → Alt n) (t : ℕ) (s : Finset (Alt n))
    (hs : ∀ g ∉ s, walkDist x t g = 0) :
    1 - (s.card : ℝ) / Fintype.card (Alt n) ≤ tvDist x t := by
  let u : ℝ := 1 / Fintype.card (Alt n)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have h (g : Alt n) : walkDist x t g + u - (if g ∈ s then 2 * u else 0) ≤
      |walkDist x t g - u| := by
    by_cases hg : g ∈ s
    · rw [if_pos hg]
      linarith [le_abs_self (walkDist x t g - u)]
    · simp [hg, hs g hg, abs_of_nonneg hu]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun g _ ↦ h g
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_walkDist,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at hsum
  have hNu : (Fintype.card (Alt n) : ℝ) * u = 1 := by
    rw [show u = (Fintype.card (Alt n) : ℝ)⁻¹ from one_div _]
    exact mul_inv_cancel₀ (by positivity)
  change 1 - (s.card : ℝ) / Fintype.card (Alt n) ≤ (∑ g, |walkDist x t g - u|) / 2
  rw [div_eq_mul_one_div (s.card : ℝ)]
  change 1 - s.card * u ≤ _
  linarith only [hsum, hNu]

/-- Reaching TV distance $1/4$ requires $(2k)^t \ge 3|A_n|/4$. Since $|A_n|=n!/2$ for
$n \ge 2$, this gives the lower bound $\Omega_k(n \log n)$ for fixed $k$. -/
@[category research solved, AMS 20 60]
theorem green_79.variants.counting_lower_bound (x : Fin k → Alt n) (t : ℕ)
    (ht : tvDist x t ≤ 1 / 4) : 3 * Fintype.card (Alt n) ≤ 4 * (2 * (k : ℕ)) ^ t := by
  let S := Finset.univ.image (letter x)
  have outside (j : ℕ) (g : Alt n) (hg : g ∉ S ^ j) : walkDist x j g = 0 := by
    induction j generalizing g with
    | zero =>
      have h : g ≠ 1 := by simpa using hg
      simp [walkDist, h]
    | succ j ih =>
      have h (a : Fin k × Bool) : walkDist x j (g * (letter x a)⁻¹) = 0 := by
        apply ih
        intro hp
        apply hg
        rw [pow_succ]
        simpa using Finset.mul_mem_mul hp (Finset.mem_image_of_mem (letter x) (Finset.mem_univ a))
      simp [walkDist, stepDist, h]
  have hS : S.card ≤ 2 * (k : ℕ) := by
    simpa [mul_comm] using (Finset.card_image_le (s := Finset.univ) (f := letter x))
  have hcard : (S ^ t).card ≤ (2 * (k : ℕ)) ^ t :=
    Finset.card_pow_le.trans (Nat.pow_le_pow_left hS t)
  have htv := (tvDist_support_bound x t (S ^ t) (outside t)).trans ht
  have hN : (0 : ℝ) < Fintype.card (Alt n) := by positivity
  have hfrac : (3 / 4 : ℝ) ≤ ((S ^ t).card : ℝ) / Fintype.card (Alt n) := by linarith
  have hmul := (le_div_iff₀ hN).mp hfrac
  have h : 3 * Fintype.card (Alt n) ≤ 4 * (S ^ t).card := by
    exact_mod_cast (show (3 : ℝ) * Fintype.card (Alt n) ≤ 4 * (S ^ t).card by linarith)
  exact h.trans (Nat.mul_le_mul_left 4 hcard)

/-- At time zero the distance on $A_3$ is $2/3$. -/
@[category test, AMS 20 60]
theorem tvDist_A3_zero (x : Fin k → Alt 3) : tvDist x 0 = 2 / 3 := by
  rw [tvDist_zero, show Fintype.card (Alt 3) = 3 by decide]
  norm_num

/-- Either $3$-cycle in $A_3$, used as the sole generator, gives distance $1/3$ after one step. -/
@[category test, AMS 20 60]
theorem tvDist_A3_one (a : Alt 3) (ha : a ≠ 1) :
    tvDist (k := 1) (fun _ ↦ a) 1 = 1 / 3 := by
  have hall : ∀ b : Alt 3, b ≠ 1 → (Finset.univ : Finset (Alt 3)) = {1, b, b⁻¹} := by decide
  have hinv : ∀ b : Alt 3, b ≠ 1 → b ≠ b⁻¹ := by decide
  have hcard : Fintype.card (Alt 3) = 3 := by decide
  have hstep (g : Alt 3) : walkDist (k := 1) (fun _ ↦ a) 1 g =
      ((if g = a then 1 else 0) + (if g = a⁻¹ then 1 else 0)) / 2 := by
    have letters : (Finset.univ : Finset (Fin (1 : ℕ+) × Bool)) =
        {(0, true), (0, false)} := by decide
    simp only [walkDist, stepDist]
    rw [letters, Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [letter, mul_eq_one_iff_eq_inv]
  unfold tvDist
  rw [hall a ha]
  have hi : a⁻¹ ≠ 1 := inv_ne_one.mpr ha
  norm_num [hstep, hcard, ha, ha.symm, hi, hi.symm, hinv a ha, (hinv a ha).symm]

end Green79
