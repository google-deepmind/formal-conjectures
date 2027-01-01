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
# Erdős Problem 524

*References:*
- [erdosproblems.com/524](https://www.erdosproblems.com/524)
- [Er61] Erdős, P., _Some unsolved problems_. Magyar Tud. Akad. Mat. Kutató Int. Közl. (1961),
  221–254, p. 253.
- [SaZy54] Salem, R. and Zygmund, A., _Some properties of trigonometric series whose terms have
  random signs_. Acta Math. (1954), 245–301.
- [LS26] Letwin, B. and Sawhney, M., _On the maxima of Littlewood polynomials on [-1,1]_.
  [arXiv:2604.19294](https://arxiv.org/abs/2604.19294).

For $t \in (0, 1)$ let $t = \sum_{k \ge 1} \epsilon_k(t) 2^{-k}$ with $\epsilon_k(t) \in \{0, 1\}$,
and let
$$M_n(t) = \max_{x \in [-1, 1]} \left| \sum_{1 \le k \le n} (-1)^{\epsilon_k(t)} x^k \right|.$$
What is the correct order of magnitude of $M_n(t)$ for almost all $t$?

Under Lebesgue measure the signs $(-1)^{\epsilon_k(t)}$ are independent Rademacher signs.
Salem and Zygmund [SaZy54] showed that $\limsup_n M_n(t) / \sqrt{2 n \log\log n} = 1$ for almost
all $t$. Letwin and Sawhney [LS26] showed that
$\liminf_n \log(M_n(t)/\sqrt n) / (\log\log n)^{1/3} = -(3\pi^2/4)^{1/3}$ for almost all $t$.
The linked formal proof also shows that, at the scale
$\psi(n) = \sqrt n \exp(-(3\pi^2/4)^{1/3} (\log\log n)^{1/3})$,
$\liminf_n M_n(t) / \psi(n)$ equals a deterministic constant $K \in (0, \infty)$ almost
everywhere.

The binary expansion is the terminating one at dyadic rationals, a null set.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace Erdos524

/-- The binary digits of `x ∈ (0, 1)`: coordinate `k` is `true` when the `(k + 1)`-th binary
digit is `0` and `false` when it is `1`, using the terminating expansion at dyadic rationals. -/
noncomputable def binaryCode (x : ℝ) : ℕ → Bool
  | 0 => decide (x < 1 / 2)
  | k + 1 => binaryCode (if x < 1 / 2 then 2 * x else 2 * x - 1) k

/-- The sign coefficients `a_k = (-1)^{ε_k}` for `k ≥ 1`, and `a_0 = 0`. -/
def coefficients (w : ℕ → Bool) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if w (k - 1) then 1 else -1

/-- The polynomial `∑_{k=1}^n a_k x^k`. -/
noncomputable def poly (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, a (k + 1) * x ^ (k + 1)

/-- The maximum `M_n = sup_{x ∈ [-1, 1]} |∑_{k=1}^n a_k x^k|`. -/
noncomputable def polyMax (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup ((fun x => |poly a n x|) '' Icc (-1) 1)

/-- The upper-envelope scale `√(2 n log log n)`. -/
noncomputable def lilScale (n : ℕ) : ℝ := Real.sqrt (2 * n * Real.log (Real.log n))

/-- The lower-envelope scale `√n · exp(-(3π²/4)^{1/3} (log log n)^{1/3})`. -/
noncomputable def lowerScale (n : ℕ) : ℝ :=
  Real.sqrt n * Real.exp (-(3 * Real.pi ^ 2 / 4) ^ ((1 : ℝ) / 3) *
    Real.log (Real.log n) ^ ((1 : ℝ) / 3))

/--
For $t \in (0, 1)$ let $t = \sum_{k \ge 1} \epsilon_k(t) 2^{-k}$ with $\epsilon_k(t) \in \{0, 1\}$.
What is the correct order of magnitude, for almost all $t$, of
$M_n(t) = \max_{x \in [-1, 1]} |\sum_{1 \le k \le n} (-1)^{\epsilon_k(t)} x^k|$?

Both envelopes are determined up to a constant: there is a deterministic $K > 0$ such that for
almost all $t$, $\limsup_n M_n(t) / \sqrt{2 n \log\log n} = 1$ [SaZy54] and
$\liminf_n M_n(t) / (\sqrt n \exp(-(3\pi^2/4)^{1/3} (\log\log n)^{1/3})) = K$.
-/
@[category research solved, AMS 26 60, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000027&version=1"]
theorem erdos_524 :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 ∧
      liminf (fun n => polyMax (coefficients (binaryCode t)) n / lowerScale n) atTop = K := by
  sorry

/--
The upper envelope [SaZy54]: for almost all $t$,
$\limsup_n M_n(t) / \sqrt{2 n \log\log n} = 1$.
-/
@[category research solved, AMS 26 60, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000027&version=1"]
theorem erdos_524.variants.upper_envelope :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      limsup (fun n => polyMax (coefficients (binaryCode t)) n / lilScale n) atTop = 1 := by
  sorry

/--
The sharp logarithmic lower envelope [LS26]: for almost all $t$,
$\liminf_n \log(M_n(t)/\sqrt n) / (\log\log n)^{1/3} = -(3\pi^2/4)^{1/3}$.
-/
@[category research solved, AMS 26 60, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000027&version=1"]
theorem erdos_524.variants.log_lower_envelope :
    ∀ᵐ t ∂volume.restrict (Ioo 0 1),
      liminf (fun n => Real.log (polyMax (coefficients (binaryCode t)) n / Real.sqrt n) /
        Real.log (Real.log n) ^ ((1 : ℝ) / 3)) atTop =
          -((3 * Real.pi ^ 2 / 4) ^ ((1 : ℝ) / 3)) := by
  sorry

end Erdos524
