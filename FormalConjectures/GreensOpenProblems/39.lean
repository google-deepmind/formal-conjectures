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
meta import Mathlib.Data.ZMod.Basic


/-!
# Green's Open Problem 39

*References:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.39)
- [BJR11] Bollobás, Béla, Svante Janson, and Oliver Riordan. "On covering by translates of a set."
  Random Structures & Algorithms 38.1‐2 (2011): 33-67.
- [CJ26] [Lean disproof of `green_39`](https://conjectures.io/results/4c981fff-af7e-4fc8-bb2e-9fe13fd7f632)
  (2026).
- [LTS26] [Lean disproof of `green_39.variant_theta`](https://github.com/lefttosolve2/open-math-agents/blob/84b6f4f40baa9e9b39e53446c6418c48d20d7602/proofs/Green39.green_39.variant_theta.lean)
  (2026).
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Green39

/--
The proportion of subsets of $\mathbb{Z}/p\mathbb{Z}$ of size $k$ that can cover
$\mathbb{Z}/p\mathbb{Z}$ using at most $c$ translates.

If p = 0 or k > p, return 0 by convention.
-/
def proportionCoverable (p k c : ℕ) : ℚ :=
  if h : p = 0 then 0
  else if k > p then 0
  else
    have : NeZero p := ⟨h⟩
    let S : Finset (Finset (ZMod p)) := Finset.powersetCard k Finset.univ
    let coverable := S.filter (fun A => ∃ T : Finset (ZMod p), T.card ≤ c ∧ A + T = Finset.univ)
    (coverable.card : ℚ) / (S.card : ℚ)

@[category test, AMS 5 60]
theorem proportionCoverable_p_p_1 : proportionCoverable 3 3 1 = 1 := by decide +kernel

@[category test, AMS 5 60]
theorem proportionCoverable_t_0 : proportionCoverable 5 2 0 = 0 := by decide +kernel

@[category test, AMS 5 60]
theorem proportionCoverable_2_1_2 : proportionCoverable 2 1 2 = 1 := by decide +kernel

@[category test, AMS 5 60]
theorem proportionCoverable_3_1_2 : proportionCoverable 3 1 2 = 0 := by decide +kernel

@[category test, AMS 5 60]
theorem proportionCoverable_a_gt_p : proportionCoverable 3 4 2 = 0 := by decide +kernel

@[category test, AMS 5 60]
theorem proportionCoverable_7_4_2 :
    proportionCoverable 7 4 2 = (3 : ℚ) / 5 := by
  decide +kernel

@[category test, AMS 5 60]
theorem proportionCoverable_11_3_4 :
    proportionCoverable 11 3 4 = (1 : ℚ) / 3 := by
  native_decide

@[category test, AMS 5 60]
theorem proportionCoverable_11_4_3 :
    proportionCoverable 11 4 3 = (1 : ℚ) / 6 := by
  native_decide

/-- The proportion of coverable sets increases with the number of translates. -/
@[category API, AMS 5 60]
theorem proportionCoverable_mono (p k : ℕ) {c d : ℕ} (h : c ≤ d) :
    proportionCoverable p k c ≤ proportionCoverable p k d := by
  unfold proportionCoverable
  split_ifs
  · rfl
  · rfl
  · dsimp only
    gcongr

/-- The proportion of coverable sets is at most $1$. -/
@[category API, AMS 5 60]
theorem proportionCoverable_le_one (p k c : ℕ) : proportionCoverable p k c ≤ 1 := by
  unfold proportionCoverable
  split_ifs with h
  · exact zero_le_one
  · exact zero_le_one
  · have : NeZero p := ⟨h⟩
    exact div_le_one_of_le₀ (by gcongr; exact Finset.filter_subset _ _) (Nat.cast_nonneg _)

/--
For every fixed $d > 0$, almost no set $A \subset \mathbb{Z}/p\mathbb{Z}$ with
$|A| = \lfloor \sqrt{p} \rfloor$ covers $\mathbb{Z}/p\mathbb{Z}$ with
$d \lfloor \sqrt{p} \rfloor$ translates. This answers `green_39` and its variants in the negative.

The statement for every $d$ is proved in Lean as `GI.zc` in [LTS26], a file by jbasdekis7. An
earlier Lean disproof of the case $d = 100$ is reported at [CJ26].
-/
@[category research solved, AMS 5 60]
theorem green_39.variants.tendsto_zero (d : ℕ) (hd : 0 < d) :
    Tendsto (fun p : {q : ℕ // q.Prime} ↦
      (proportionCoverable p (Nat.sqrt p) (d * Nat.sqrt p) : ℝ)) atTop (𝓝 0) := by
  sorry

/-- No bound of the form $d \lfloor \sqrt{p} \rfloor$ on the number of translates suffices. -/
@[category API, AMS 5 60]
theorem not_tendsto_one_of_le {c : {q : ℕ // q.Prime} → ℕ} (d : ℕ) (hd : 0 < d)
    (hc : ∀ᶠ p in atTop, c p ≤ d * Nat.sqrt p) :
    ¬ Tendsto (fun p : {q : ℕ // q.Prime} ↦ (proportionCoverable p (Nat.sqrt p) (c p) : ℝ))
      atTop (𝓝 1) := by
  intro h
  have : Nonempty {q : ℕ // q.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  refine zero_ne_one (tendsto_nhds_unique (green_39.variants.tendsto_zero d hd)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
      (hc.mono fun p hp ↦ ?_) (.of_forall fun p ↦ ?_)))
  · exact_mod_cast proportionCoverable_mono _ _ hp
  · exact_mod_cast proportionCoverable_le_one _ _ _

/--
If $A \subset \mathbb{Z}/p\mathbb{Z}$ is random, $|A| = \sqrt{p}$, can we almost surely cover
$\mathbb{Z}/p\mathbb{Z}$ with $100\sqrt{p}$ translates of $A$? [Gr24]

The answer is no. See `green_39.variants.tendsto_zero`.
-/
@[category research solved, question, AMS 5 60]
theorem green_39 :
    ¬ Tendsto
      (fun p : {q : ℕ // q.Prime} ↦
        let k := Nat.sqrt p
        let c := 100 * k
        (proportionCoverable p k c : ℝ))
      atTop (𝓝 1) :=
  not_tendsto_one_of_le 100 (by norm_num) (.of_forall fun _ ↦ le_rfl)

/--
"I do not know how to answer this even with 100 replaced by 1.01." [Gr24]

The answer is no. See `green_39.variants.tendsto_zero`.
-/
@[category research solved, question, AMS 5 60]
theorem green_39.variant_101 :
    ¬ Tendsto
      (fun p : {q : ℕ // q.Prime} ↦
        let k := Nat.sqrt p
        let c := ⌊1.01 * (k : ℝ)⌋₊
        (proportionCoverable p k c : ℝ))
      atTop (𝓝 1) :=
  not_tendsto_one_of_le 2 (by norm_num) (.of_forall fun p ↦ Nat.floor_le_of_le <| by
    push_cast; gcongr; norm_num)

/--
Similar questions are interesting with $\sqrt{p}$ replaced by $p^\theta$ for any $\theta \le 1/2$. [Gr24]

NOTE: using $C p^\theta$ translates as stated makes the conjecture trivially false by the pigeonhole
principle. Indeed for a set of size $p^\theta$, we cover at most $C p^{2\theta}$ elements, which is
strictly less than $p$ for $\theta < 1/2$. We interpret the question as asking whether
$O(p^{1-\theta})$ translates suffice. This generalizes the main conjecture where
$\sqrt{p} = p^{1-1/2}$.

The answer is no, already for $\theta = 1/2$. See `green_39.variants.tendsto_zero`.
-/
@[category research solved, question, AMS 5 60]
theorem green_39.variant_theta :
    ¬ ∀ (θ : ℝ), 0 < θ → θ ≤ 1/2 →
    ∃ C > 1, Tendsto
      (fun p : {q : ℕ // q.Prime} ↦
        let k := ⌊(p : ℝ) ^ θ⌋₊
        let c := ⌊C * (p : ℝ) ^ (1 - θ)⌋₊
        (proportionCoverable p k c : ℝ))
      atTop (𝓝 1) := by
  intro H
  obtain ⟨C, hC, h⟩ := H (1 / 2) (by norm_num) le_rfl
  have hp (p : ℕ) : (p : ℝ) ^ (1 - 1 / 2 : ℝ) = √p ∧ (p : ℝ) ^ (1 / 2 : ℝ) = √p :=
    ⟨by rw [Real.sqrt_eq_rpow]; norm_num, (Real.sqrt_eq_rpow _).symm⟩
  simp only [hp, Real.nat_floor_real_sqrt_eq_nat_sqrt] at h
  refine not_tendsto_one_of_le (2 * ⌈C⌉₊) (by positivity) (.of_forall fun p ↦ ?_) h
  have h₁ : (1 : ℝ) ≤ Nat.sqrt p := by exact_mod_cast Nat.sqrt_pos.2 p.2.pos
  have h₂ : √(p : ℝ) ≤ Nat.sqrt p + 1 := Real.real_sqrt_le_nat_sqrt_succ
  refine Nat.floor_le_of_le ?_
  push_cast
  nlinarith [Nat.le_ceil C, mul_le_mul_of_nonneg_left h₂ (by linarith : (0 : ℝ) ≤ C)]

end Green39
