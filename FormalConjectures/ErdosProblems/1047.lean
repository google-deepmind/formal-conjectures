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
# Erdős Problem 1047

*References:*
- [erdosproblems.com/1047](https://www.erdosproblems.com/1047)
- [EHP58] Erdős, P. and Herzog, F. and Piranian, G., *Metric properties of polynomials*.
  J. Analyse Math. (1958), 125-148.
- [Go66] Goodman, A. W., *On the convexity of the level curves of a polynomial*.
  Proc. Amer. Math. Soc. (1966), 358-361.
- [Po61] Pommerenke, Ch., *On metric properties of complex polynomials*. Michigan Math. J.
  (1961), 97-115.
-/

@[expose] public section

open Polynomial

namespace Erdos1047

/-- The sublevel set $\{ z: \lvert f(z)\rvert\leq c\}$ of a polynomial $f\in\mathbb{C}[x]$. -/
def sublevelSet (f : ℂ[X]) (c : ℝ) : Set ℂ := {z : ℂ | ‖f.eval z‖ ≤ c}

/-- The strict sublevel set $\{ z: \lvert f(z)\rvert< c\}$ of a polynomial $f\in\mathbb{C}[x]$. -/
def strictSublevelSet (f : ℂ[X]) (c : ℝ) : Set ℂ := {z : ℂ | ‖f.eval z‖ < c}

/-- The connected components of a set `s ⊆ ℂ`, viewed as subsets of `ℂ`. -/
def componentsIn (s : Set ℂ) : Set (Set ℂ) :=
  {t : Set ℂ | ∃ z ∈ s, t = connectedComponentIn s z}

set_option linter.style.formal_proof_palomar false in
/--
Let $f\in \mathbb{C}[x]$ be a monic polynomial with $m$ distinct roots, and let $c>0$ be a
constant small enough such that $\{ z: \lvert f(z)\rvert\leq c\}$ has $m$ distinct connected
components.

Must all these components be convex?

A question of Grunsky, which was reported by Erdős, Herzog, and Piranian [EHP58].

The answer is no, as shown by Pommerenke [Po61], who showed that, if $k$ is sufficiently large,
and $f(z)=z^k(z-a)$ where $a$ is sufficiently close to $(1+\frac{1}{k})k^{\frac{1}{k+1}}$, then
$\{ z: \lvert f(z)\rvert\leq 1\}$ has two components, and the component which contains $0$ is
not convex.

This was formalized in Lean by Alexeev using Aristotle.
-/
@[category research solved, question, AMS 30 52, formal_proof using lean4 at
"https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos1047.lean"]
theorem erdos_1047 :
    ¬ ∀ (f : ℂ[X]) (m : ℕ) (c : ℝ), f.Monic → (f.rootSet ℂ).ncard = m → 0 < c →
      (componentsIn (sublevelSet f c)).ncard = m →
        ∀ t ∈ componentsIn (sublevelSet f c), Convex ℝ t := by
  sorry

/--
The answer is no, as shown by Pommerenke [Po61], who showed that, if $k$ is sufficiently large,
and $f(z)=z^k(z-a)$ where $a$ is sufficiently close to $(1+\frac{1}{k})k^{\frac{1}{k+1}}$, then
$\{ z: \lvert f(z)\rvert\leq 1\}$ has two components, and the component which contains $0$ is
not convex.
-/
@[category research solved, AMS 30 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000008"]
theorem erdos_1047.variants.pommerenke :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ,
      (1 + 1 / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) < a →
        a < (1 + 1 / (k : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) + δ →
          (componentsIn (sublevelSet (X ^ k * (X - C (a : ℂ))) 1)).ncard = 2 ∧
          ¬ Convex ℝ (connectedComponentIn (sublevelSet (X ^ k * (X - C (a : ℂ))) 1) 0) := by
  sorry

/--
Goodman [Go66] proved that one of the three components of
$$\{ z: \lvert (z^2+1)(z-2)^2\rvert < 5^{3/2}/4\}$$
is not convex.
-/
@[category research solved, AMS 30 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000008"]
theorem erdos_1047.variants.goodman :
    (componentsIn (strictSublevelSet ((X ^ 2 + 1) * (X - C 2) ^ 2)
        ((5 : ℝ) ^ ((3 : ℝ) / 2) / 4))).ncard = 3 ∧
      ∃ t ∈ componentsIn (strictSublevelSet ((X ^ 2 + 1) * (X - C 2) ^ 2)
        ((5 : ℝ) ^ ((3 : ℝ) / 2) / 4)), ¬ Convex ℝ t := by
  sorry

/--
Goodman [Go66] constructed an example with simple roots, of degree $4$.
-/
@[category research solved, AMS 30 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000054"]
theorem erdos_1047.variants.goodman_simple_roots :
    ∃ (f : ℂ[X]) (c : ℝ), f.Monic ∧ f.natDegree = 4 ∧ (f.rootSet ℂ).ncard = 4 ∧ 0 < c ∧
      (componentsIn (sublevelSet f c)).ncard = 4 ∧
      ∃ t ∈ componentsIn (sublevelSet f c), ¬ Convex ℝ t := by
  sorry

/--
The referee of the paper [Go66] also gave the example of $\lvert z(z^5-1)\rvert< 5\cdot 6^{-6/5}$.
-/
@[category research solved, AMS 30 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000008"]
theorem erdos_1047.variants.referee :
    (componentsIn (strictSublevelSet (X * (X ^ 5 - 1))
        (5 * (6 : ℝ) ^ (-(6 : ℝ) / 5)))).ncard = 6 ∧
      ∃ t ∈ componentsIn (strictSublevelSet (X * (X ^ 5 - 1))
        (5 * (6 : ℝ) ^ (-(6 : ℝ) / 5))), ¬ Convex ℝ t := by
  sorry

def erdos_1047.variants.max_non_convex_components.answer (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else if n = 2 then 1 else if n = 3 then 2 else n

set_option linter.style.formal_proof_palomar false in
/--
Goodman raises the question of the maximum number of non-convex components of
$\{ z: \lvert f(z)\rvert < c\}$ that are possible as a function of the degree of $f$, where
$f$ ranges over all monic polynomials of degree $n$ and $c$ over all positive constants.

The maximum is $0$ for $n \le 1$, $1$ for $n = 2$, $2$ for $n = 3$, and $n$ for $n \ge 4$.
-/
@[category research solved, question value, AMS 30 52, formal_proof using lean4 at
"https://github.com/KitaKen1/erdos-1047-max-nonconvex-components/blob/87cc8666968b8228778fae5c5e54465128a864f6/lean/Erdos1047MaxNonConvexFC.lean#L31160-L31164"]
theorem erdos_1047.variants.max_non_convex_components (n : ℕ) :
    IsGreatest {k : ℕ | ∃ (f : ℂ[X]) (c : ℝ), f.Monic ∧ f.natDegree = n ∧ 0 < c ∧
      {t ∈ componentsIn (strictSublevelSet f c) | ¬ Convex ℝ t}.ncard = k}
      (erdos_1047.variants.max_non_convex_components.answer n) := by
  sorry

end Erdos1047
