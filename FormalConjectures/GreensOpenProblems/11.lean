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
# Ben Green's Open Problem 11

*References:*
- [Gr26] [Ben Green's Open Problem 11](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.11)
- [PSS23] Peluse, Sarah, Ashwin Sah, and Mehtaab Sawhney. "Effective bounds for Roth's theorem
  with shifted square common difference." [arXiv:2309.08359](https://arxiv.org/abs/2309.08359)
  (2023).
- [Le23] Leng, James. "Efficient equidistribution of nilsequences."
  [arXiv:2312.10772](https://arxiv.org/abs/2312.10772) (2023).
- [AS25] Altman, Daniel, and Mehtaab Sawhney. "On polynomial progressions via transference."
  [arXiv:2506.13010](https://arxiv.org/abs/2506.13010) (2025).
- [TT21] Tao, Terence, and Joni Teräväinen. "Quantitative bounds for Gowers uniformity of the
  Möbius and von Mangoldt functions." [arXiv:2107.02158](https://arxiv.org/abs/2107.02158)
  (2021).
-/

@[expose] public section

namespace Green11

/-- $A$ contains no 3-term progression $x, x + d, x + 2d$ whose common difference $d$
satisfies $P$. -/
def ThreeAPFreeWith (P : ℕ → Prop) (A : Finset ℕ) : Prop :=
  ∀ x d, P d → x ∈ A → x + d ∈ A → x + 2 * d ∉ A

/-- The largest size of a subset of $\{1, \dots, N\}$ with no 3-term progression whose common
difference satisfies $P$. -/
noncomputable def r (P : ℕ → Prop) (N : ℕ) : ℕ :=
  open scoped Classical in
  ((Finset.Icc 1 N).powerset.filter (ThreeAPFreeWith P)).sup Finset.card

/-- $d = n^2 - 1$ for some $n \ge 2$.

We take $n \ge 2$, so that $d > 0$. [PSS23] and [AS25] also forbid the difference $-1$, which
comes from $n = 0$. By `r_le_three_mul` this changes $r(N)$ by at most a factor of $3$. -/
def IsSquareMinusOne (d : ℕ) : Prop :=
  ∃ n, 2 ≤ n ∧ d = n ^ 2 - 1

/-- $d = p - 1$ for some prime $p$. -/
def IsPrimeMinusOne (d : ℕ) : Prop :=
  ∃ p, p.Prime ∧ d = p - 1

@[category API, AMS 5 11]
theorem card_le_r {P : ℕ → Prop} {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (h : ThreeAPFreeWith P A) : A.card ≤ r P N := by
  classical
  unfold r
  convert Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, h⟩)

@[category API, AMS 5 11]
theorem exists_card_eq_r (P : ℕ → Prop) (N : ℕ) :
    ∃ A ⊆ Finset.Icc 1 N, ThreeAPFreeWith P A ∧ A.card = r P N := by
  classical
  have hne : ((Finset.Icc 1 N).powerset.filter (ThreeAPFreeWith P)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset _, fun x d _ hx ↦ by simp at hx⟩⟩
  obtain ⟨A, hA, h⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  refine ⟨A, hA.1, hA.2, ?_⟩
  unfold r
  convert h.symm

@[category API, AMS 5 11]
theorem r_le (P : ℕ → Prop) (N : ℕ) : r P N ≤ N := by
  obtain ⟨A, hA, -, h⟩ := exists_card_eq_r P N
  simpa [← h] using Finset.card_le_card hA

/-- Also forbidding the common difference $1$ decreases $r(N)$ by at most a factor of $3$. -/
@[category API, AMS 5 11]
theorem r_le_three_mul (P : ℕ → Prop) (N : ℕ) :
    r P N ≤ 3 * r (fun d ↦ P d ∨ d = 1) N := by
  obtain ⟨A, hA, hfree, hcard⟩ := exists_card_eq_r P N
  rw [← hcard]
  by_contra! hlt
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := (· % 3)) (t := Finset.range 3)
    (fun x _ ↦ Finset.mem_range.mpr (Nat.mod_lt x three_pos)) (by simpa using hlt)
  refine (card_le_r ((Finset.filter_subset _ _).trans hA) ?_).not_gt hj
  rintro x d (hd | rfl) hx hxd hx2d <;> rw [Finset.mem_filter] at hx hxd hx2d
  · exact hfree x d hd hx.1 hxd.1 hx2d.1
  · omega

/-- The progression $1, 4, 7$ has common difference $3 = 2^2 - 1$, so $r(7) = 6$ in (i). -/
@[category test, AMS 5 11]
theorem r_isSquareMinusOne_seven : r IsSquareMinusOne 7 = 6 := by
  refine le_antisymm ?_ (card_le_r (A := {1, 2, 3, 5, 6, 7}) (by decide) ?_)
  · obtain ⟨A, hA, hfree, h⟩ := exists_card_eq_r IsSquareMinusOne 7
    rw [← h]
    by_contra! hlt
    have hA7 : A = Finset.Icc 1 7 := Finset.eq_of_subset_of_card_le hA (by simp; omega)
    exact hfree 1 3 ⟨2, le_rfl, rfl⟩ (by simp [hA7]) (by simp [hA7]) (by simp [hA7])
  · rintro x d ⟨n, hn, rfl⟩ hx hxd hx2d
    have : 4 ≤ n ^ 2 := by nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hxd hx2d
    omega

/-- The progression $1, 2, 3$ has common difference $1 = 2 - 1$, so $r(3) = 2$ in (ii). -/
@[category test, AMS 5 11]
theorem r_isPrimeMinusOne_three : r IsPrimeMinusOne 3 = 2 := by
  refine le_antisymm ?_ (card_le_r (A := {1, 2}) (by decide) ?_)
  · obtain ⟨A, hA, hfree, h⟩ := exists_card_eq_r IsPrimeMinusOne 3
    rw [← h]
    by_contra! hlt
    have hA3 : A = Finset.Icc 1 3 := Finset.eq_of_subset_of_card_le hA (by simp; omega)
    exact hfree 1 1 ⟨2, Nat.prime_two, rfl⟩ (by simp [hA3]) (by simp [hA3]) (by simp [hA3])
  · rintro x d ⟨p, hp, rfl⟩ hx - hx2d
    have := hp.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx2d
    omega

/--
Problem 11 (i): find reasonable bounds for the largest density of a set $A \subseteq [N]$ with no
3-term progression whose common difference is a square minus one.

Green regards a bound of the shape $N e^{-(\log \log N)^c}$ as reasonable. This bound follows
from [AS25, Theorem 1.1] with $P(y) = y^2 + 2y$, which uses [Le23].
-/
@[category research solved, question, AMS 5 11]
theorem green_11_i :
    ∃ c > (0 : ℝ), (fun N ↦ (r IsSquareMinusOne N : ℝ)) ≪
      fun N ↦ N * Real.exp (-(Real.log (Real.log N) ^ c)) := by
  sorry

/--
[PSS23, Theorem 1.1] proved the bound $N / \log_m N$ for (i), where $\log_m$ is the $m$-fold
iterated logarithm. One may take $m = 200$.
-/
@[category research solved, AMS 5 11]
theorem green_11_i.variants.iterated_log :
    ∃ m : ℕ, (fun N ↦ (r IsSquareMinusOne N : ℝ)) ≪
      fun N ↦ N / Real.log^[m] (N : ℝ) := by
  sorry

/--
Problem 11 (ii): find reasonable bounds for the largest density of a set $A \subseteq [N]$ with
no 3-term progression whose common difference is a prime minus one.

We ask for a bound of the shape $N e^{-(\log \log N)^c}$, which Green regards as reasonable in
(i). The best bound recorded in [Gr26] is `green_11_ii.variants.tao_teravainen`.
-/
@[category research open, question, AMS 5 11]
theorem green_11_ii :
    ∃ c > (0 : ℝ), (fun N ↦ (r IsPrimeMinusOne N : ℝ)) ≪
      fun N ↦ N * Real.exp (-(Real.log (Real.log N) ^ c)) := by
  sorry

/--
[TT21, Theorem 1.8] proved the bound $N e^{-(\log \log \log N)^c}$ for (ii).
-/
@[category research solved, AMS 5 11]
theorem green_11_ii.variants.tao_teravainen :
    ∃ c > (0 : ℝ), (fun N ↦ (r IsPrimeMinusOne N : ℝ)) ≪
      fun N ↦ N * Real.exp (-(Real.log (Real.log (Real.log N)) ^ c)) := by
  sorry

end Green11
