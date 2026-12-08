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
# Number of $n$-step excursions on the 11-dimensional f.c.c. lattice

$a(n)$ is the number of walks of $n$ steps in $\mathbb{Z}^{11}$ that start and end at the origin,
where every step is a vector $(s_1, \dots, s_{11})$ with $s_1^2 + \dots + s_{11}^2 = 2$, i.e. it has
exactly two nonzero entries, each $\pm 1$. The probability generating function is
$P(z) = \sum_{n \ge 0} a(n) (z/220)^n$.

*References:*
- [A271674](https://oeis.org/A271674)
- S. Hassani, C. Koutschan, J-M. Maillard, N. Zenine, *Lattice Green functions: the
  d-dimensional face-centred cubic lattice, d = 8, 9, 10, 11, 12*, J. Phys. A: Math. Theor.
  **49** (2016), 164003, [doi:10.1088/1751-8113/49/16/164003](https://doi.org/10.1088/1751-8113/49/16/164003),
  [arXiv:1601.05657](https://arxiv.org/abs/1601.05657)
- C. Koutschan, [Computations for higher-dimensional fcc lattices](http://www.koutschan.de/data/fcc1/)
-/

@[expose] public section

namespace OeisA271674

open PowerSeries

/-- The steps of the 11-dimensional f.c.c. lattice: integer vectors with squared norm $2$ (every
such vector has entries in $\{-1, 0, 1\}$). -/
def steps : Finset (Fin 11 → ℤ) :=
  (Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)).filter fun v => ∑ i, v i ^ 2 = 2

/-- The number of $n$-step walks on the 11-dimensional f.c.c. lattice that start and end at the
origin. -/
def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => steps).filter fun w => ∑ k, w k = 0).card

/-- The probability generating function $P(z) = \sum_{n \ge 0} a(n) (z/220)^n$. -/
noncomputable def P : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ) / 220 ^ n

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
"The function P(z) conjecturally satisfies a linear ODE of order 27 with polynomial coefficients
of degree 409 (see link above)."

Stated as: there are polynomials $q_0, \dots, q_{27}$ of degree at most $409$, with
$q_{27} \ne 0$, such that $\sum_{i=0}^{27} q_i(z) P^{(i)}(z) = 0$ as formal power series.
-/
@[category research open, AMS 5 33 34]
theorem ode_order_27 :
    ∃ q : Fin 28 → Polynomial ℚ, q 27 ≠ 0 ∧ (∀ i, (q i).natDegree ≤ 409) ∧
      ∑ i : Fin 28, (q i : PowerSeries ℚ) * (derivative ℚ)^[(i : ℕ)] P = 0 := by
  sorry

end OeisA271674
