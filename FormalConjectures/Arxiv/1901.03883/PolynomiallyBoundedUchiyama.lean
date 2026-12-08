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
# Uchiyama's similarity criterion for polynomially bounded operators

Let $S$ be the unilateral shift on the Hardy space $H^2$ and let $h_\lambda(z) =
1/(1 - \bar\lambda z)$ be the reproducing kernels. Uchiyama's criterion: let $T$ be a contraction
on a Hilbert space $H$ and let $X : H \to H^2$ be a quasiaffinity (injective with dense range)
with $XT = SX$. If $\|X^* h_\lambda\| \ge c (1 - |\lambda|^2)^{-1/2}$ for some $c > 0$ and all
$|\lambda| < 1$, then $T$ is similar to $S$. Gamal' shows that this fails for power bounded
operators and says that it remains open whether it holds for polynomially bounded operators.

We model $H^2$ by its space of Taylor coefficients $\ell^2(\mathbb{N})$. Then $S$ is the right
shift, $h_\lambda$ has coefficients $\bar\lambda^n$, and
$\|X^* h_\lambda\| = \sup_{\|x\| \le 1} |\sum_n (Xx)_n \lambda^n|$.

*References:*
- [arXiv:1901.03883](https://arxiv.org/abs/1901.03883)
- [On power bounded operators with holomorphic eigenvectors. II](https://doi.org/10.14232/actasm-020-283-1)
  by *Maria F. Gamal'*, Acta Sci. Math. (Szeged) 86 (2020), 549–562
-/

@[expose] public section

namespace Arxiv.«1901.03883»

/-- The coefficient model $\ell^2(\mathbb{N})$ of the Hardy space $H^2$. -/
local notation "H2" => lp (fun _ : ℕ => ℂ) 2

/-- `T` is polynomially bounded: $\|p(T)\| \le C \max_{|z| \le 1} |p(z)|$ for every complex
polynomial $p$. -/
def PolyBounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : Prop :=
  ∃ C > 0, ∀ (p : Polynomial ℂ) (M : ℝ),
    (∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ M) → ‖Polynomial.aeval T p‖ ≤ C * M

/-- `f ∘ T = S ∘ f`, where $S$ is the right shift on coefficients. -/
def ShiftIntertwines {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (f : H → H2) : Prop :=
  ∀ x : H, f (T x) 0 = 0 ∧ ∀ n : ℕ, f (T x) (n + 1) = f x n

/--
Does Uchiyama's criterion hold for polynomially bounded operators? Let $T$ be polynomially
bounded on $H$ and let $X : H \to H^2$ be a quasiaffinity with $XT = SX$. If
$\|X^* h_\lambda\| \ge c (1 - |\lambda|^2)^{-1/2}$ for some $c > 0$ and all $|\lambda| < 1$, is
$T$ similar to $S$?
-/
@[category research open, question, AMS 47]
theorem uchiyama_criterion_polynomially_bounded :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : H →L[ℂ] H) (X : H →L[ℂ] H2),
      PolyBounded T → Function.Injective X → DenseRange X → ShiftIntertwines T X →
      (∃ c > 0, ∀ l : ℂ, ‖l‖ < 1 → ∃ x : H, ‖x‖ ≤ 1 ∧
        c / Real.sqrt (1 - ‖l‖ ^ 2) ≤ ‖∑' n, X x n * l ^ n‖) →
      ∃ Y : H ≃L[ℂ] H2, ShiftIntertwines T Y := by
  sorry

end Arxiv.«1901.03883»
