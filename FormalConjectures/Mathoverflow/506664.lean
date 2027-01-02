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
# Mathoverflow 506664

Let $a\in[18/27,19/27]$ and $c\in[20/27,21/27]$ be rational numbers with finite ternary
expansions
$$a=\sum_{i=1}^k\frac{a_i}{3^i},\qquad c=\sum_{i=1}^k\frac{c_i}{3^i},$$
where each $a_i,c_i\in\{0,2\}$, with $a_1=c_1=2$, $a_2=c_2=0$, $a_3=0$, and $c_3=2$.
Let $L=3^{-k}$ for an integer $k\ge 5$.
Are there infinitely many triples $(a,c,L)$ such that
$$a^2+\left(c+\frac{2L}{3}\right)^2<1<\left(a+\frac{L}{3}\right)^2+(c+L)^2$$
and
$$\left(a+\frac{2L}{3}\right)^2+c^2<1<\left(c+\frac{L}{3}\right)^2+(a+L)^2?$$
An affirmative answer would imply that the unit circle contains uncountably many points whose
coordinates are transcendental numbers in the middle-third Cantor set.

The answer is yes. A computer-assisted proof, with a Lean 4 formalization of
`mathoverflow_506664`, is given in [Ma26].

*References:*
- [mathoverflow/506664](https://mathoverflow.net/questions/506664), asked by user
  [*user109015*](https://mathoverflow.net/users/109015/user109015).
- [Ma26] N. Mascort, *MathOverflow 506664: infinitely many Cantor squares crossed twice by the
  unit circle (computer-assisted proof)*, Zenodo, 2026,
  [doi:10.5281/zenodo.25841222](https://doi.org/10.5281/zenodo.25841222).
-/

@[expose] public section

namespace Mathoverflow506664

/-- The rational number $\sum_{i=1}^k d_i/3^i$, with $d_i$ stored at index $i-1$. -/
def ternary (k : ℕ) (d : ℕ → ℕ) : ℚ :=
  ∑ i ∈ Finset.range k, (d i : ℚ) / 3 ^ (i + 1)

/-- The triples $(a,c,L)$ satisfying the ternary expansion conditions and both pairs of
strict inequalities. -/
def solutions : Set (ℚ × ℚ × ℚ) :=
  {t | ∃ (k : ℕ) (da dc : ℕ → ℕ), 5 ≤ k ∧
    (∀ i < k, (da i = 0 ∨ da i = 2) ∧ (dc i = 0 ∨ dc i = 2)) ∧
    da 0 = 2 ∧ dc 0 = 2 ∧ da 1 = 0 ∧ dc 1 = 0 ∧ da 2 = 0 ∧ dc 2 = 2 ∧
    t.1 = ternary k da ∧ t.2.1 = ternary k dc ∧ t.2.2 = (1 : ℚ) / 3 ^ k ∧
    t.1 ∈ Set.Icc (18 / 27 : ℚ) (19 / 27) ∧
    t.2.1 ∈ Set.Icc (20 / 27 : ℚ) (21 / 27) ∧
    t.1 ^ 2 + (t.2.1 + 2 * t.2.2 / 3) ^ 2 < 1 ∧
    1 < (t.1 + t.2.2 / 3) ^ 2 + (t.2.1 + t.2.2) ^ 2 ∧
    (t.1 + 2 * t.2.2 / 3) ^ 2 + t.2.1 ^ 2 < 1 ∧
    1 < (t.2.1 + t.2.2 / 3) ^ 2 + (t.1 + t.2.2) ^ 2}

/-- Are there infinitely many triples $(a,c,L)$ satisfying the stated conditions?
Yes: proved in [Ma26](https://doi.org/10.5281/zenodo.25841222). -/
@[category research solved, question, AMS 11]
theorem mathoverflow_506664 : solutions.Infinite := by
  sorry

/-- For $k=5$, the triple $(2/3,20/27,3^{-5})$ is a solution. -/
@[category test, AMS 11]
theorem mathoverflow_506664.test_five :
    ((2 / 3 : ℚ), (20 / 27 : ℚ), (1 / 243 : ℚ)) ∈ solutions := by
  refine ⟨5, (fun i => if i = 0 then 2 else 0),
    (fun i => if i = 0 ∨ i = 2 then 2 else 0), by norm_num, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    constructor <;> dsimp only <;> split_ifs <;> simp
  all_goals norm_num [ternary, Finset.sum_range_succ, Set.mem_Icc]

end Mathoverflow506664
