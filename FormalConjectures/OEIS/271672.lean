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
# Number of $n$-step excursions on the 9-dimensional f.c.c. lattice

$a(n)$ is the number of walks of $n$ steps in $\mathbb{Z}^{9}$ that start and end at the origin,
where every step is a vector $(s_1, \dots, s_{9})$ with $s_1^2 + \dots + s_{9}^2 = 2$, i.e. it has
exactly two nonzero entries, each $\pm 1$. The probability generating function is
$P(z) = \sum_{n \ge 0} a(n) (z/144)^n$.

*References:*
- [A271672](https://oeis.org/A271672)
- S. Hassani, C. Koutschan, J-M. Maillard, N. Zenine, *Lattice Green functions: the
  d-dimensional face-centred cubic lattice, d = 8, 9, 10, 11, 12*, J. Phys. A: Math. Theor.
  **49** (2016), 164003, [doi:10.1088/1751-8113/49/16/164003](https://doi.org/10.1088/1751-8113/49/16/164003),
  [arXiv:1601.05657](https://arxiv.org/abs/1601.05657)
- C. Koutschan, [Computations for higher-dimensional fcc lattices](http://www.koutschan.de/data/fcc1/)
-/

@[expose] public section

namespace OeisA271672

open PowerSeries

/-- The steps of the 9-dimensional f.c.c. lattice: integer vectors with squared norm $2$ (every
such vector has entries in $\{-1, 0, 1\}$). -/
def steps : Finset (Fin 9 → ℤ) :=
  (Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)).filter fun v => ∑ i, v i ^ 2 = 2

/-- The number of $n$-step walks on the 9-dimensional f.c.c. lattice that start and end at the
origin. -/
def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => steps).filter fun w => ∑ k, w k = 0).card

/-- The probability generating function $P(z) = \sum_{n \ge 0} a(n) (z/144)^n$. -/
noncomputable def P : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ) / 144 ^ n

@[category test, AMS 5]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 5]
theorem a_1 : a 1 = 0 := by
  simp only [a, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Fintype.mem_piFinset,
    Fin.sum_univ_one]
  intro w hw h0
  have := (Finset.mem_filter.1 (hw 0)).2
  simp [h0] at this

/--
"a(n) conjecturally satisfies a linear recurrence equation of order 22 with polynomial
coefficients of degree 151 (see link above)."

Stated as: there are polynomials $p_0, \dots, p_{22}$ of degree at most $151$, with
$p_{22} \ne 0$, such that $\sum_{i=0}^{22} p_i(n) a(n+i) = 0$ for all $n \ge 0$.
-/
@[category research open, AMS 5 33 39]
theorem recurrence_order_22 :
    ∃ p : Fin 23 → Polynomial ℚ, p 22 ≠ 0 ∧ (∀ i, (p i).natDegree ≤ 151) ∧
      ∀ n : ℕ, ∑ i : Fin 23, (p i).eval (n : ℚ) * (a (n + i) : ℚ) = 0 := by
  sorry

/--
"The function P(z) conjecturally satisfies a linear ODE of order 18 with polynomial coefficients
of degree 169 (see link above)."

Stated as: there are polynomials $q_0, \dots, q_{18}$ of degree at most $169$, with
$q_{18} \ne 0$, such that $\sum_{i=0}^{18} q_i(z) P^{(i)}(z) = 0$ as formal power series.
-/
@[category research open, AMS 5 33 34]
theorem ode_order_18 :
    ∃ q : Fin 19 → Polynomial ℚ, q 18 ≠ 0 ∧ (∀ i, (q i).natDegree ≤ 169) ∧
      ∑ i : Fin 19, (q i : PowerSeries ℚ) * (derivative ℚ)^[(i : ℕ)] P = 0 := by
  sorry

end OeisA271672
