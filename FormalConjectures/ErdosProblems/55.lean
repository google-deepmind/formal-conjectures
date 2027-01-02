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
# Erdős Problem 55

*References:*
- [erdosproblems.com/55](https://www.erdosproblems.com/55)
- [BuEr85] Burr, S. A. and Erdős, P., *Completeness properties of perturbed sequences*.
  J. Number Theory 21 (1985), 184–200.
- [Er95] Erdős, P., *Some of my favourite problems in various branches of combinatorics*.
  Combinatorics, Paul Erdős is eighty, Vol. 2 (1995), 1–16.
- [CFP21] Conlon, D., Fox, J., and Pham, H. T., *Subset sums, completeness and colorings*.
  [arXiv:2104.14766](https://arxiv.org/abs/2104.14766)
-/

@[expose] public section

open Filter

namespace Erdos55

/-- A set `A ⊆ ℕ` is *Ramsey `r`-complete* if `r > 0` and for every `r`-colouring `c : ℕ → Fin r`,
every sufficiently large natural number can be written as a sum of distinct monochromatic elements
of `A` (different integers may use different colours). -/
def IsRamseyComplete (r : ℕ) (A : Set ℕ) : Prop :=
  0 < r ∧ ∀ c : ℕ → Fin r, ∀ᶠ n in atTop, ∃ i : Fin r, n ∈ subsetSums (A ∩ c ⁻¹' {i})

/--
A set of integers $A$ is Ramsey $r$-complete if, whenever $A$ is $r$-coloured, all sufficiently
large integers can be written as a monochromatic sum of distinct elements of $A$.

Conlon, Fox, and Pham [CFP21, Theorem 1.1] determined the optimal growth rate up to an absolute
constant factor: for every $r \ge 2$, there exists a Ramsey $r$-complete set
$A \subseteq \mathbb{N}$ with $|A \cap \{1, \dots, N\}| \le C r (\log N)^2$ for all sufficiently
large $N$, and conversely there exists $c > 0$ such that no $A \subseteq \mathbb{N}$ satisfying
$|A \cap \{1, \dots, N\}| \le c r (\log N)^2$ for all sufficiently large $N$ is Ramsey $r$-complete.
-/
@[category research solved, AMS 5 11]
theorem erdos_55 :
    (∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r → ∃ A : Set ℕ, IsRamseyComplete r A ∧
      ∀ᶠ N : ℕ in atTop, ((A ∩ Set.Icc 1 N).ncard : ℝ) ≤ C * r * (Real.log N) ^ 2) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r → ∀ A : Set ℕ,
      (∀ᶠ N : ℕ in atTop, ((A ∩ Set.Icc 1 N).ncard : ℝ) ≤ c * r * (Real.log N) ^ 2) →
      ¬ IsRamseyComplete r A) := by
  sorry

/-- Upper bound (sparse existence) of Conlon–Fox–Pham [CFP21, Theorem 1.1]: there is an absolute
constant $C > 0$ such that for every $r \ge 2$, there is a Ramsey $r$-complete set $A$ with
$|A \cap \{1, \dots, N\}| \le C r (\log N)^2$ for all sufficiently large $N$. -/
@[category research solved, AMS 5 11]
theorem erdos_55.variants.upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r → ∃ A : Set ℕ, IsRamseyComplete r A ∧
      ∀ᶠ N : ℕ in atTop, ((A ∩ Set.Icc 1 N).ncard : ℝ) ≤ C * r * (Real.log N) ^ 2 := by
  sorry

/-- Lower bound (non-existence) of Conlon–Fox–Pham [CFP21, Theorem 1.1]: there is an absolute
constant $c > 0$ such that for every $r \ge 2$, no set $A$ with
$|A \cap \{1, \dots, N\}| \le c r (\log N)^2$ for all sufficiently large $N$ is Ramsey
$r$-complete. -/
@[category research solved, AMS 5 11]
theorem erdos_55.variants.lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r → ∀ A : Set ℕ,
      (∀ᶠ N : ℕ in atTop, ((A ∩ Set.Icc 1 N).ncard : ℝ) ≤ c * r * (Real.log N) ^ 2) →
      ¬ IsRamseyComplete r A := by
  sorry

/-- No set is Ramsey `0`-complete. -/
@[category test, AMS 5 11]
theorem not_isRamseyComplete_zero (A : Set ℕ) : ¬ IsRamseyComplete 0 A :=
  fun h ↦ Nat.lt_irrefl 0 h.1

/-- Ramsey `1`-completeness coincides with ordinary additive completeness `IsAddComplete`. -/
@[category test, AMS 5 11]
theorem isRamseyComplete_one_iff (A : Set ℕ) : IsRamseyComplete 1 A ↔ IsAddComplete A := by
  constructor
  · intro ⟨_, h⟩
    filter_upwards [h (fun _ ↦ 0)] with n ⟨i, hi⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    exact subsetSums_mono Set.inter_subset_left hi
  · intro h
    refine ⟨Nat.one_pos, fun c ↦ ?_⟩
    filter_upwards [h] with n hn
    refine ⟨0, subsetSums_mono (fun x hx ↦ ?_) hn⟩
    exact ⟨hx, show c x = 0 from Subsingleton.elim _ _⟩

/-- Ramsey `r`-completeness is monotone in the set `A`. -/
@[category test, AMS 5 11]
theorem isRamseyComplete_mono {r : ℕ} {A B : Set ℕ} (hAB : A ⊆ B) (hA : IsRamseyComplete r A) :
    IsRamseyComplete r B := by
  refine ⟨hA.1, fun c ↦ ?_⟩
  filter_upwards [hA.2 c] with n ⟨i, hi⟩
  exact ⟨i, subsetSums_mono (Set.inter_subset_inter_left _ hAB) hi⟩

/-- Every finite set fails to be Ramsey `r`-complete. -/
@[category test, AMS 5 11]
theorem not_isRamseyComplete_of_finite {r : ℕ} {A : Set ℕ} (hA : A.Finite) :
    ¬ IsRamseyComplete r A := by
  intro ⟨hr, h⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h (fun _ ↦ ⟨0, hr⟩))
  set S := ∑ a ∈ hA.toFinset, a
  obtain ⟨i, B, hB, hsum⟩ := hN (max N (S + 1)) (le_max_left _ _)
  have hle : ∑ a ∈ B, a ≤ S :=
    Finset.sum_le_sum_of_subset fun x hx ↦ hA.mem_toFinset.mpr (hB hx).1
  omega

/-- The set of powers of `2` is Ramsey `1`-complete (every natural number has a binary expansion),
though not Ramsey `2`-complete. -/
@[category test, AMS 5 11]
theorem isRamseyComplete_one_powersOfTwo :
    IsRamseyComplete 1 {n : ℕ | ∃ k : ℕ, n = 2 ^ k} := by
  rw [isRamseyComplete_one_iff]
  refine eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩
  clear ‹0 ≤ n›
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact zero_mem_subsetSums _
    · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmlt : m < n := by omega
        obtain ⟨B, hB, hsum⟩ := ih m hmlt
        refine ⟨B.image (2 * ·), ?_, ?_⟩
        · intro x hx
          simp only [Finset.coe_image, Set.mem_image] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          obtain ⟨k, rfl⟩ := hB hy
          exact ⟨k + 1, by ring⟩
        · rw [Finset.sum_image (fun a _ b _ h ↦ by omega), ← Finset.mul_sum, ← hsum]
          omega
      · have hmlt : m < n := by omega
        obtain ⟨B, hB, hsum⟩ := ih m hmlt
        have h1not : 1 ∉ B.image (2 * ·) := by
          simp only [Finset.mem_image]
          rintro ⟨y, _, hy⟩
          omega
        refine ⟨insert 1 (B.image (2 * ·)), ?_, ?_⟩
        · intro x hx
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image,
            Set.mem_image] at hx
          rcases hx with rfl | ⟨y, hy, rfl⟩
          · exact ⟨0, by norm_num⟩
          · obtain ⟨k, rfl⟩ := hB hy
            exact ⟨k + 1, by ring⟩
        · rw [Finset.sum_insert h1not, Finset.sum_image (fun a _ b _ h ↦ by omega),
            ← Finset.mul_sum, ← hsum]
          omega

end Erdos55
