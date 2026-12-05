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
# Mathoverflow 370517

For integers $d, n \ge 0$, let $B_{d, n}$ denote the set of real homogeneous polynomials
$f \in \mathbb{R}[x_1, \dots, x_n]_d$ such that $|f(x)| \le 1$ for every Euclidean unit vector
$x \in S^{n - 1} \subset \mathbb{R}^n$. Elementary universal polynomials exist for $d = 1$ (with
$N = n + 1$) and $d = 2$ (with $N = 2n$, or $N = 3n$ using silent variables). For $d = 3$ and every
$n$, do there exist $N$ and a single polynomial $F \in B_{3, N}$ such that every $f \in B_{3, n}$
has the form $f = F \circ U$ for some Euclidean linear isometry $U : \mathbb{R}^n \to \mathbb{R}^N$?

The question was posed on August 31, 2020, and edited on September 3, 2020 after comments by Fedor
Nazarov (`fedja`) and Fedor Petrov clarifying that $U$ is a norm-preserving linear map and fixing a
detail in the $d = 1$ construction. The answer is negative for every $n \ge 6$ (via first-order
Stiefel contact rigidity of the normalized complex Hesse pencil on $\mathbb{C}^3 \cong \mathbb{R}^6$
and the smooth Morse–Sard theorem), whereas an affirmative universal cubic exists in $B_{3, 7}$ for
every $n \le 2$ (via Cartan's isoparametric cubic on $\mathrm{Sym}_3^0(\mathbb{R}) \oplus
\mathbb{R}^2$). Determining the exact dimensional threshold $n_*(3) \in \{3, 4, 5, 6\}$ remains
open.

*Reference:* [mathoverflow/370517](https://mathoverflow.net/questions/370517) asked by
[*Hans*](https://mathoverflow.net/users/36563/hans)
-/

@[expose] public section

namespace Mathoverflow370517

/-- The set `B_{d, n}` of real homogeneous degree-`d` polynomials in `n` variables bounded in
absolute value by `1` on the Euclidean unit sphere. -/
def IsBoundedHomog (d n : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop :=
  f.IsHomogeneous d ∧
    ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → |MvPolynomial.eval (fun i ↦ x i) f| ≤ 1

set_option linter.style.formal_proof_palomar false in
/--
Negative answer to [mathoverflow/370517](https://mathoverflow.net/questions/370517): it is false
that for every `n : ℕ` there exist `N : ℕ` and `F ∈ B_{3, N}` representing every `f ∈ B_{3, n}` by
precomposition with a Euclidean linear isometry `U : ℝⁿ →ₗᵢ[ℝ] ℝᴺ`.
-/
@[category research solved, question, AMS 14 26 46 52, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-370517/blob/efa8529343e7600512796058768dba98287df6db/Mathoverflow370517.lean#L5095"]
theorem mathoverflow_370517 :
    ¬ (∀ n : ℕ, ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
      IsBoundedHomog 3 N F ∧
      ∀ f : MvPolynomial (Fin n) ℝ, IsBoundedHomog 3 n f →
        ∃ U : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
          ∀ x : EuclideanSpace ℝ (Fin n),
            MvPolynomial.eval (fun i ↦ x i) f =
              MvPolynomial.eval (fun i ↦ (U x) i) F) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
For every dimension `n ≥ 6`, there exist no `N : ℕ` and `F ∈ B_{3, N}` whose linear-isometric
pullbacks exhaust `B_{3, n}`.
-/
@[category research solved, AMS 14 26 46 52, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-370517/blob/efa8529343e7600512796058768dba98287df6db/Mathoverflow370517.lean#L5107"]
theorem mathoverflow_370517.variants.not_exists_universal_cubic (n : ℕ) (hn : 6 ≤ n) :
    ¬ ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
        IsBoundedHomog 3 N F ∧
        ∀ f : MvPolynomial (Fin n) ℝ, IsBoundedHomog 3 n f →
          ∃ U : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
            ∀ x : EuclideanSpace ℝ (Fin n),
              MvPolynomial.eval (fun i ↦ x i) f =
                MvPolynomial.eval (fun i ↦ (U x) i) F := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Low-dimensional affirmative counterpart: for every dimension `n ≤ 2`, there exist `N : ℕ` (in fact
`N = 7`, achieved by Cartan's isoparametric cubic on `Sym₃⁰(ℝ) ⊕ ℝ²`) and `F ∈ B_{3, N}` whose
linear-isometric pullbacks exhaust `B_{3, n}`.
-/
@[category research solved, AMS 14 26 46 52, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-370517/blob/efa8529343e7600512796058768dba98287df6db/Mathoverflow370517.lean#L5120"]
theorem mathoverflow_370517.variants.exists_universal_cubic_le_two (n : ℕ) (hn : n ≤ 2) :
    ∃ (N : ℕ) (F : MvPolynomial (Fin N) ℝ),
      IsBoundedHomog 3 N F ∧
      ∀ f : MvPolynomial (Fin n) ℝ, IsBoundedHomog 3 n f →
        ∃ U : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
          ∀ x : EuclideanSpace ℝ (Fin n),
            MvPolynomial.eval (fun i ↦ x i) f =
              MvPolynomial.eval (fun i ↦ (U x) i) F := by
  sorry

end Mathoverflow370517

end
