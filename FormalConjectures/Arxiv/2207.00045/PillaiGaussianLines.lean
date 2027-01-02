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
# Extending a problem of Pillai to Gaussian lines

*Reference:* [arXiv:2207.00045](https://arxiv.org/abs/2207.00045)
**Extending a problem of Pillai to Gaussian lines**
by *Elsa Magness, Brian Nugent, Leanne Robertson*
-/

@[expose] public section

namespace Arxiv.«2207.00045»

/-- The `k`-th Gaussian integer $\alpha + k \delta$ on the Gaussian line through $\alpha$ with
direction $\delta$. -/
def linePoint (α δ : GaussianInt) (k : ℤ) : GaussianInt := α + k * δ

/--
The line $\{\alpha + k \delta\}$ is a primitive Gaussian line: $\delta = c + di$ with
$\gcd(c, d) = 1$, so that $\delta$ is the shortest step between Gaussian integers on the line, and
the Gaussian integers on the line do not all share a common divisor (equivalently, $\alpha$ and
$\delta$ are coprime).
-/
def IsPrimitiveLine (α δ : GaussianInt) : Prop :=
  Int.gcd δ.re δ.im = 1 ∧ IsCoprime α δ

/--
The `n` consecutive Gaussian integers $\alpha + k \delta, \dots, \alpha + (k + n - 1) \delta$ of the
line have the property that none of them is coprime to all the others. A run has at least two terms,
matching the minimum length in the definition of $g_L$; this excludes the empty run, for which the
condition holds vacuously.
-/
def IsPillaiRun (α δ : GaussianInt) (n : ℕ) (k : ℤ) : Prop :=
  2 ≤ n ∧ ∀ i ∈ Finset.range n, ∃ j ∈ Finset.range n, j ≠ i ∧
    ¬ IsCoprime (linePoint α δ (k + i)) (linePoint α δ (k + j))

/--
For a primitive Gaussian line $L$, let $g_L$ be the smallest $n$ such that $L$ contains $n$
consecutive Gaussian integers none of which is coprime to all the others. On the real line this is
Pillai's problem, where $g = G = 17$.

**Conjecture.** $g_L$ can be arbitrarily large: for every $N$ there is a primitive Gaussian line on
which no run of fewer than $N$ consecutive Gaussian integers has the property. The paper proves that
$g_L \ge 7$ for every line and that $g_L \ge 260000$ for infinitely many lines.
-/
@[category research open, AMS 11]
theorem gL_unbounded (N : ℕ) :
    ∃ α δ : GaussianInt, IsPrimitiveLine α δ ∧ ∀ n < N, ∀ k : ℤ, ¬ IsPillaiRun α δ n k := by
  sorry

/--
For a primitive Gaussian line $L$, let $G_L$ be the smallest $m$ such that for every $n \ge m$ the
line $L$ contains $n$ consecutive Gaussian integers none of which is coprime to all the others.

**Conjecture.** $G_L$ can be arbitrarily large: for every $N$ there is a primitive Gaussian line
and some $n \ge N$ for which no run of $n$ consecutive Gaussian integers has the property.
Since $g_L \le G_L$, this follows from `gL_unbounded`.
-/
@[category research open, AMS 11]
theorem GL_unbounded (N : ℕ) :
    ∃ α δ : GaussianInt, IsPrimitiveLine α δ ∧ ∃ n ≥ N, ∀ k : ℤ, ¬ IsPillaiRun α δ n k := by
  sorry

end Arxiv.«2207.00045»
