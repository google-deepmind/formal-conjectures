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
# Mathoverflow 462681: Completely split primes with roots outside an interval

Let $f(x) \in \mathbb{Z}[x]$ be a nonconstant polynomial with no rational roots. By the
Chebotarev density theorem there are infinitely many primes $p$ such that $f$ splits into
linear factors over $\mathbb{F}_p$. Let $0 < \alpha < \beta < 1$. Are there infinitely many
primes $p$ such that $f$ splits completely over $\mathbb{F}_p$ and every root of $f$ in
$\mathbb{F}_p$ lies outside the interval $[\alpha p, \beta p]$?

A comment points out that the statement as written has trivial obstructions for non-monic
polynomials, for instance $f(x) = 2x^2 - x + 1$, and the asker agreed that $f$ should be
assumed monic. We therefore assume $f$ monic. Roots in $\mathbb{F}_p$ are represented by
their standard representatives in $\{0, \ldots, p - 1\}$.

*References:*
- [mathoverflow/462681](https://mathoverflow.net/questions/462681)
-/

@[expose] public section

namespace Mathoverflow462681

open Polynomial

/-- The reduction of $f$ modulo $p$ splits completely and every root in $\mathbb{F}_p$,
represented in $\{0, \ldots, p - 1\}$, lies outside $[\alpha p, \beta p]$. -/
def SplitsAvoidingInterval (f : ℤ[X]) (α β : ℝ) (p : ℕ) : Prop :=
  (f.map (Int.castRingHom (ZMod p))).Splits ∧
    ∀ r : ZMod p, (f.map (Int.castRingHom (ZMod p))).eval r = 0 →
      ¬ (α * p ≤ (r.val : ℝ) ∧ (r.val : ℝ) ≤ β * p)

/-- For monic $f \in \mathbb{Z}[x]$ with no rational roots and $0 < \alpha < \beta < 1$, are
there infinitely many primes $p$ such that $f$ splits completely modulo $p$ and all its roots
modulo $p$ lie outside $[\alpha p, \beta p]$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_462681 :
    ∀ f : ℤ[X], f.Monic → 0 < f.natDegree → (∀ q : ℚ, aeval q f ≠ 0) →
      ∀ α β : ℝ, 0 < α → α < β → β < 1 →
        {p : ℕ | p.Prime ∧ SplitsAvoidingInterval f α β p}.Infinite := by
  sorry

end Mathoverflow462681
