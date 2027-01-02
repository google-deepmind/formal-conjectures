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
# Kung–Traub conjecture

A *multipoint iterative method without memory* for finding a simple root $r$ of a nonlinear
function $f : \mathbb{R} \to \mathbb{R}$ uses $n \ge 1$ adaptive evaluations of $f$ (or its
derivatives) per iteration step: starting from a current iterate $x$, it sequentially selects
evaluation points $y_0 = \psi_0(x)$, $y_1 = \psi_1(x, z_0)$, $\dots$,
$y_{n-1} = \psi_{n-1}(x, z_0, \dots, z_{n-2})$, observes $z_k = f(y_k)$ (or
$z_k = f^{(d_k)}(y_k)$), and computes the next iterate $\Phi(f)(x) = \phi(x, z_0, \dots, z_{n-1})$.

In 1974, Kung and Traub [KT74] constructed families of multipoint methods without memory using $n$
evaluations per step that achieve local order of convergence $2^{n-1}$ (generalizing Steffensen's
method and Newton's method for $n = 2$), and conjectured that $2^{n-1}$ is the optimal (maximum
possible) order of convergence for any multipoint iteration without memory using $n$ evaluations.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Kung%E2%80%93Traub_conjecture)
- [KT74] H. T. Kung and J. F. Traub, *Optimal Order of One-Point and Multipoint Iteration*,
  Journal of the ACM **21** (1974), no. 4, 643–651.
-/

@[expose] public section

namespace KungTraubConjecture

/-- A multipoint iterative method without memory using `n` function evaluations per step.
At stage `k : Fin n`, given the current iterate `x` and the `k` previously observed function
values, `query k (x, vals)` chooses the next evaluation point `y_k`, at which `f y_k` is
evaluated. After `n` evaluations, `update (x, vals)` computes the next iterate. -/
structure MultipointMethod (n : ℕ) where
  /-- The `k`-th adaptive query point as a function of the current iterate `x` and the `k`
  previously observed function values. -/
  query : ∀ k : Fin n, (ℝ × (Fin k → ℝ)) → ℝ
  /-- The update rule computing the next iterate from `x` and all `n` observed values. -/
  update : (ℝ × (Fin n → ℝ)) → ℝ

/-- Compute the vector of the first `k` observed function values when applying `M` to `f` at
`x`. -/
def MultipointMethod.evalValues {n : ℕ} (M : MultipointMethod n) (f : ℝ → ℝ) (x : ℝ) :
    (k : ℕ) → k ≤ n → (Fin k → ℝ)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := M.evalValues f x k (Nat.le_of_succ_le hk)
    Fin.snoc prev (f (M.query ⟨k, hk⟩ (x, prev)))

/-- One step of the multipoint iterative method `M` applied to `f` at `x`. -/
def MultipointMethod.eval {n : ℕ} (M : MultipointMethod n) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  M.update (x, M.evalValues f x n le_rfl)

/-- A multipoint method `M` has local order of convergence at least `p` on the class of
real-analytic functions with a simple root if for every entire real-analytic function
`f : ℝ → ℝ` and every simple root `r` of `f` (`f r = 0` and `deriv f r ≠ 0`), there exist
`C > 0` and `δ > 0` such that `|M.eval f x - r| ≤ C * |x - r| ^ p` whenever
`0 < |x - r| < δ`. -/
def MultipointMethod.HasOrderAtLeast {n : ℕ} (M : MultipointMethod n) (p : ℝ) : Prop :=
  ∀ (f : ℝ → ℝ) (r : ℝ), AnalyticOnNhd ℝ f Set.univ → f r = 0 → deriv f r ≠ 0 →
    ∃ C > 0, ∃ δ > 0, ∀ x : ℝ, 0 < |x - r| → |x - r| < δ →
      |M.eval f x - r| ≤ C * |x - r| ^ p

/--
**Kung–Traub conjecture** (1974).

For every $n \ge 1$, no multipoint iterative method without memory using $n$ function evaluations
per step can achieve a local order of convergence strictly greater than $2^{n-1}$ on the class of
real-analytic functions with a simple root.
-/
@[category research open, AMS 41 65]
theorem kung_traub_conjecture :
    ∀ n : ℕ, 1 ≤ n → ∀ M : MultipointMethod n, ∀ p : ℝ,
      (2 : ℝ) ^ (n - 1) < p → ¬ M.HasOrderAtLeast p := by
  sorry

/-- A multipoint iterative method without memory using `n` evaluations of `f` and its derivatives
per step. At stage `k : Fin n`, given the current iterate `x` and the `k` previously observed
values, `query k (x, vals)` chooses a pair `(y_k, d_k)` and observes `iteratedDeriv d_k f y_k`. -/
structure MultipointDerivMethod (n : ℕ) where
  /-- The `k`-th adaptive query `(y_k, d_k)`, specifying the evaluation point `y_k` and derivative
  order `d_k`. -/
  query : ∀ k : Fin n, (ℝ × (Fin k → ℝ)) → ℝ × ℕ
  /-- The update rule computing the next iterate from `x` and all `n` observed values. -/
  update : (ℝ × (Fin n → ℝ)) → ℝ

/-- Compute the vector of the first `k` observed function or derivative values when applying `M`
to `f` at `x`. -/
noncomputable def MultipointDerivMethod.evalValues {n : ℕ} (M : MultipointDerivMethod n)
    (f : ℝ → ℝ) (x : ℝ) : (k : ℕ) → k ≤ n → (Fin k → ℝ)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := M.evalValues f x k (Nat.le_of_succ_le hk)
    let q := M.query ⟨k, hk⟩ (x, prev)
    Fin.snoc prev (iteratedDeriv q.2 f q.1)

/-- One step of the derivative-allowing multipoint iterative method `M` applied to `f` at `x`. -/
noncomputable def MultipointDerivMethod.eval {n : ℕ} (M : MultipointDerivMethod n)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  M.update (x, M.evalValues f x n le_rfl)

/-- A derivative-allowing multipoint method `M` has local order of convergence at least `p` on
the class of real-analytic functions with a simple root if for every entire real-analytic
function `f : ℝ → ℝ` and every simple root `r` of `f`, there exist `C > 0` and `δ > 0` such that
`|M.eval f x - r| ≤ C * |x - r| ^ p` whenever `0 < |x - r| < δ`. -/
def MultipointDerivMethod.HasOrderAtLeast {n : ℕ} (M : MultipointDerivMethod n) (p : ℝ) : Prop :=
  ∀ (f : ℝ → ℝ) (r : ℝ), AnalyticOnNhd ℝ f Set.univ → f r = 0 → deriv f r ≠ 0 →
    ∃ C > 0, ∃ δ > 0, ∀ x : ℝ, 0 < |x - r| → |x - r| < δ →
      |M.eval f x - r| ≤ C * |x - r| ^ p

/--
**Kung–Traub conjecture (with derivative evaluations)** (1974).

For every $n \ge 1$, no multipoint iterative method without memory using $n$ evaluations of $f$ and
its derivatives per step can achieve a local order of convergence strictly greater than $2^{n-1}$
on the class of real-analytic functions with a simple root.
-/
@[category research open, AMS 41 65]
theorem kung_traub_conjecture.variants.with_derivatives :
    ∀ n : ℕ, 1 ≤ n → ∀ M : MultipointDerivMethod n, ∀ p : ℝ,
      (2 : ℝ) ^ (n - 1) < p → ¬ M.HasOrderAtLeast p := by
  sorry

/-- Embed a function-evaluation `MultipointMethod n` into `MultipointDerivMethod n` by setting
every derivative order to `0`. -/
def MultipointMethod.toDerivMethod {n : ℕ} (M : MultipointMethod n) : MultipointDerivMethod n where
  query k p := (M.query k p, 0)
  update := M.update

@[category API, AMS 41 65]
lemma MultipointMethod.toDerivMethod_evalValues {n : ℕ} (M : MultipointMethod n) (f : ℝ → ℝ)
    (x : ℝ) (k : ℕ) (hk : k ≤ n) :
    M.toDerivMethod.evalValues f x k hk = M.evalValues f x k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [MultipointDerivMethod.evalValues, MultipointMethod.evalValues]
    rw [ih (Nat.le_of_succ_le hk)]
    simp [MultipointMethod.toDerivMethod]

/-- Embedding a `MultipointMethod` into `MultipointDerivMethod` preserves its step evaluation. -/
@[category API, AMS 41 65]
theorem MultipointMethod.toDerivMethod_eval {n : ℕ} (M : MultipointMethod n) (f : ℝ → ℝ)
    (x : ℝ) : M.toDerivMethod.eval f x = M.eval f x := by
  simp only [MultipointDerivMethod.eval, MultipointMethod.eval, M.toDerivMethod_evalValues]
  rfl

/-- The trivial 1-evaluation method that ignores its query and returns `x`. -/
def identityMethod : MultipointMethod 1 where
  query _ p := p.1
  update p := p.1

/-- The trivial 1-evaluation method attains order `1 = 2^(1-1)`. -/
@[category test, AMS 41 65]
theorem identityMethod_hasOrderAtLeast_one : identityMethod.HasOrderAtLeast 1 := by
  intro f r _ _ _
  refine ⟨1, one_pos, 1, one_pos, fun x _ _ => ?_⟩
  simp [MultipointMethod.eval, identityMethod]

/-- Steffensen's method as a 2-evaluation multipoint method without memory:
$y_0 = x$, $y_1 = x + f(x)$, and $\Phi(f)(x) = x - \frac{f(x)^2}{f(x + f(x)) - f(x)}$. -/
noncomputable def steffensen : MultipointMethod 2 where
  query
    | ⟨0, _⟩, (x, _) => x
    | ⟨1, _⟩, (x, vals) => x + vals 0
  update
    | (x, vals) => x - (vals 0) ^ 2 / (vals 1 - vals 0)

/-- Evaluating `steffensen` yields the classical Steffensen iteration formula. -/
@[category test, AMS 41 65]
theorem steffensen_eval (f : ℝ → ℝ) (x : ℝ) :
    steffensen.eval f x = x - (f x) ^ 2 / (f (x + f x) - f x) := by
  simp [MultipointMethod.eval, MultipointMethod.evalValues, steffensen, Fin.snoc]

/-- Concrete check of Steffensen's method on $f(x) = x^2 - 2$ at $x = 2$. -/
@[category test, AMS 41 65]
theorem steffensen_eval_sq_sub_two :
    steffensen.eval (fun x => x ^ 2 - 2) 2 = 5 / 3 := by
  rw [steffensen_eval]
  norm_num

/-- Newton's method as a 2-evaluation derivative-allowing multipoint method without memory:
it evaluates $f(x)$ and $f'(x)$ and returns $x - f(x) / f'(x)$. -/
noncomputable def newton : MultipointDerivMethod 2 where
  query
    | ⟨0, _⟩, (x, _) => (x, 0)
    | ⟨1, _⟩, (x, _) => (x, 1)
  update
    | (x, vals) => x - vals 0 / vals 1

/-- Evaluating `newton` yields the classical Newton–Raphson iteration formula. -/
@[category test, AMS 41 65]
theorem newton_eval (f : ℝ → ℝ) (x : ℝ) :
    newton.eval f x = x - f x / deriv f x := by
  simp [MultipointDerivMethod.eval, MultipointDerivMethod.evalValues, newton,
    iteratedDeriv_zero, iteratedDeriv_one, Fin.snoc]

end KungTraubConjecture
