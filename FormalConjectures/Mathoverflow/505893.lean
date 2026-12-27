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
# Mathoverflow 505893: Sign changes of the squarefree counting error term

Let $Q(x)$ be the number of squarefree positive integers at most $x$, and let
$\Delta(x) = Q(x) - x / \zeta(2)$. It is known that $\Delta$ changes sign infinitely often. Let
$N(x)$ be the number of sign changes of $\Delta$ on $[1, x]$. Numerical experiments and heuristics
led the author to conjecture that $N(x) \sim x^{3/4}$ as $x \to \infty$. This file records that
conjecture as a question.

The main statement counts sign changes of $\Delta$ at real points $t_i \in [1, x]$. The variant
`mathoverflow_505893.variants.integer_points` counts sign changes only at integer points
$t_i \in [1, x]$.

*References:*
- [mathoverflow/505893](https://mathoverflow.net/questions/505893).
-/

@[expose] public section

namespace Mathoverflow505893

open Filter Asymptotics

/-- $Q(x)$, the number of squarefree positive integers at most $x$. -/
noncomputable def squarefreeCount (x : ℝ) : ℕ :=
  {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ Squarefree n}.ncard

/-- The error term $\Delta(x) = Q(x) - x / \zeta(2)$. -/
noncomputable def squarefreeError (x : ℝ) : ℝ :=
  squarefreeCount x - x / (riemannZeta 2).re

/-- $\Delta$ changes sign between $s$ and $t$: it is nonzero at both points and the two values have
opposite signs. -/
def ChangesSignBetween (s t : ℝ) : Prop :=
  squarefreeError s * squarefreeError t < 0

/-- $N(x)$, the number of sign changes of $\Delta$ at real points $t_i \in [1, x]$: the largest $m$
such that there are real points $1 \leq t_0 < t_1 < \dots < t_m \leq x$ at which consecutive values
of $\Delta$ have opposite signs. -/
noncomputable def signChanges (x : ℝ) : ℕ :=
  sSup {m : ℕ | ∃ t : ℕ → ℝ, StrictMono t ∧ 1 ≤ t 0 ∧ t m ≤ x ∧
    ∀ i < m, ChangesSignBetween (t i) (t (i + 1))}

/-- Is the number $N(x)$ of sign changes of $\Delta(t) = Q(t) - t / \zeta(2)$ at real points
$t_i \in [1, x]$ asymptotic to $x^{3/4}$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_505893 :
    (fun x : ℝ => (signChanges x : ℝ)) ~[atTop] fun x : ℝ => x ^ (3 / 4 : ℝ) := by
  sorry

/-- The number of sign changes of $\Delta$ at integer points $t_i \in [1, x]$: the largest $m$
such that there are integers $1 \leq t_0 < t_1 < \dots < t_m \leq x$ at which consecutive values
of $\Delta$ have opposite signs. -/
noncomputable def signChangesInt (x : ℝ) : ℕ :=
  sSup {m : ℕ | ∃ t : ℕ → ℕ, StrictMono t ∧ 1 ≤ t 0 ∧ (t m : ℝ) ≤ x ∧
    ∀ i < m, ChangesSignBetween (t i) (t (i + 1))}

/-- Is the number of sign changes of $\Delta(t) = Q(t) - t / \zeta(2)$ at integer points
$t_i \in [1, x]$ asymptotic to $x^{3/4}$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_505893.variants.integer_points :
    (fun x : ℝ => (signChangesInt x : ℝ)) ~[atTop] fun x : ℝ => x ^ (3 / 4 : ℝ) := by
  sorry

end Mathoverflow505893
