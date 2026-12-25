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
# Komlós conjecture

The Komlós conjecture in discrepancy theory: there is a universal constant $K$ such
that for all $n, m$ and all vectors $v\_1, \dots, v\_n \in \mathbb{R}^m$ with
$\|v\_i\|\_2 \le 1$, there exist signs $\varepsilon\_i \in \{-1, +1\}$ such that
$$\left\|\sum\_{i=1}^n \varepsilon\_i v\_i\right\|\_\infty \le K.$$

For a long time the best known bound was due to Banaszczyk, who proved that one can always
achieve $O(\sqrt{\log n})$. The Beck–Fiala theorem on the discrepancy of sparse set systems
is a special case (up to scaling), and the conjecture implies the Beck–Fiala
conjecture that set systems of degree $t$ have discrepancy $O(\sqrt{t})$.

The conjecture was proved in September 2026 by Guo, Fang and Lu with $K = 3\sqrt{2\pi}$.
Karingula and Lovett gave an elementary proof with $K = 36$. A formalisation of their proof is
recorded in the `formal_proof` attributes below.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Discrepancy_theory#Major_open_problems)
- [W. Banaszczyk, *Balancing vectors and Gaussian measures of n-dimensional convex bodies*,
  Random Structures & Algorithms **12** (1998), 351–360](https://doi.org/10.1002/(SICI)1098-2418(199807)12:4%3C351::AID-RSA3%3E3.0.CO;2-S)
- [J. Spencer, *Six standard deviations suffice*,
  Trans. Amer. Math. Soc. **289** (1985), 679–706](https://doi.org/10.1090/S0002-9947-1985-0784009-0)
- [S. Guo, E. X. Fang and J. Lu, *Vector balancing via directional total variation*,
  arXiv:2609.11189](https://arxiv.org/abs/2609.11189)
- [S. R. Karingula and S. Lovett, *An elementary proof of the Komlós conjecture*,
  arXiv:2609.20979](https://arxiv.org/abs/2609.20979)
- D. Kunisky, *The discrepancy of unsatisfiable matrices and a lower bound for the Komlós
  conjecture constant*, SIAM J. Discrete Math. **37** (2023), 586–603.
- [Tao's optimization constant 24a](https://teorth.github.io/optimizationproblems/constants/24a.html)
-/

@[expose] public section

namespace KomlosConjecture

set_option linter.style.formal_proof_palomar false in
/--
**The Komlós conjecture**

There exists a universal constant $K > 0$ such that for all $n, m \in \mathbb{N}$ and
all vectors $v\_1, \dots, v\_n \in \mathbb{R}^m$ with $\|v\_i\|\_2 \le 1$ (encoded here as
$\sum\_j v\_{ij}^2 \le 1$), there exist signs $\varepsilon\_i \in \{-1, +1\}$ such that
$\left\|\sum\_i \varepsilon\_i v\_i\right\|\_\infty \le K$, i.e.
$\left|\sum\_i \varepsilon\_i v\_{ij}\right| \le K$ for every coordinate $j$.

Proved by Guo, Fang and Lu with $K = 3\sqrt{2\pi}$ and by Karingula and Lovett with $K = 36$.
-/
@[category research solved, AMS 5, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/416b6597cb193b6745748fdfef0d64342c71dae9/FormalConjectures/Wikipedia/KomlosConjecture.lean#L64"]
theorem komlos_conjecture :
    ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) (v : Fin n → Fin m → ℝ),
      (∀ i, ∑ j, (v i j) ^ 2 ≤ 1) →
      ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ j, |∑ i, ε i * v i j| ≤ K := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
**Banaszczyk's theorem**

There exists a constant $C > 0$ such that for all $n, m \in \mathbb{N}$ and all vectors
$v\_1, \dots, v\_n \in \mathbb{R}^m$ with $\|v\_i\|\_2 \le 1$, there exist signs
$\varepsilon\_i \in \{-1, +1\}$ such that
$\left\|\sum\_i \varepsilon\_i v\_i\right\|\_\infty \le C \sqrt{\log(n + 2)}$.
This was the best known bound towards the Komlós conjecture before its solution. (The shift
$n + 2$ inside the logarithm is a harmless normalization keeping it positive for
$n \in \{0, 1\}$.) It follows from the Komlós conjecture with $C = 36 / \sqrt{\log 2}$.

[W. Banaszczyk, *Balancing vectors and Gaussian measures of n-dimensional convex bodies*,
Random Structures & Algorithms **12** (1998), 351–360.]
-/
@[category research solved, AMS 5, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/416b6597cb193b6745748fdfef0d64342c71dae9/FormalConjectures/Wikipedia/KomlosConjecture.lean#L86"]
theorem komlos_conjecture.variants.banaszczyk :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (v : Fin n → Fin m → ℝ),
      (∀ i, ∑ j, (v i j) ^ 2 ≤ 1) →
      ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ j, |∑ i, ε i * v i j| ≤ C * Real.sqrt (Real.log (n + 2)) := by
  sorry

/--
Sanity check: with no vectors at all ($n = 0$), the empty signed sum is $0$ in every
coordinate, so any constant bound holds.
-/
@[category test, AMS 5]
theorem komlos_conjecture.variants.zero_vectors (m : ℕ) (v : Fin 0 → Fin m → ℝ) :
    ∃ ε : Fin 0 → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ j, |∑ i, ε i * v i j| ≤ 1 :=
  ⟨Fin.elim0, fun i => i.elim0, by simp⟩

/-- **Tao's optimization constant 24a / Komlós discrepancy constant**: the smallest constant `K`
such that every square matrix whose columns have Euclidean norm at most `1` admits signs making
every coordinate of the signed column sum at most `K` in absolute value. -/
@[optimization_constant "24a"]
noncomputable def komlosConstant : ℝ :=
  sInf {K : ℝ | 0 < K ∧ ∀ (n : ℕ) (v : Fin n → Fin n → ℝ),
    (∀ i, ∑ j, (v i j) ^ 2 ≤ 1) →
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ j, |∑ i, ε i * v i j| ≤ K}

/-- A lower bound of Kunisky [Kun2023]: `1 + √2 ≤ C24`. -/
@[category research solved, AMS 5]
theorem komlosConstant_lower_bound : 1 + Real.sqrt 2 ≤ komlosConstant := by
  sorry

/-- An upper bound of Karingula–Lovett [KL2026], with a Lean check: `C24 ≤ 36`. -/
@[category research solved, AMS 5]
theorem komlosConstant_upper_bound : komlosConstant ≤ 36 := by
  sorry

def komlosConstant_eq.answer : ℝ := sorry

/-- What is the exact value of the Komlós discrepancy constant? -/
@[category research open, question value, AMS 5]
theorem komlosConstant_eq : komlosConstant = komlosConstant_eq.answer := by
  sorry

end KomlosConjecture
