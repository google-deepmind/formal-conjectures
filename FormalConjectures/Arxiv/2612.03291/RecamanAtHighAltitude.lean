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
public import FormalConjectures.OEIS.«5132»

/-!
# Recamán's sequence at high altitude

Chardine studies the growth of Recamán's sequence $a(n)$ (OEIS A005132) and the number $S(N)$
of subtractions among its first $N$ steps. He proves $\limsup a(N)/N^2 \le 1/14$ and
$3/7 \le \liminf S(N)/N$, $S(N) \le N/2$. The Witness–descent conjecture (Conjecture 7.3), a
statement about finite words, would imply $a(N) = o(N^2)$ and $S(N)/N \to 1/2$ (Corollary 7.4).
Those two consequences are stated here directly, in terms of the sequence.

*Reference:* [arxiv/2612.03291](https://arxiv.org/abs/2612.03291)
**Recamán's sequence at high altitude**
by *Clément Chardine*
-/

@[expose] public section

namespace Arxiv.«2612.03291»

open Filter Asymptotics OeisA5132

/-- The number $S(N)$ of subtractions among the first $N$ steps of Recamán's sequence. Step $n$ is
a subtraction exactly when $a(n) < a(n - 1)$. -/
def subtractions (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter fun n => a n < a (n - 1)).card

/--
Recamán's sequence grows subquadratically: $a(N) = o(N^2)$.
This follows from Conjecture 7.3 (Corollary 7.4).
-/
@[category research open, AMS 11]
theorem recaman_little_o : (fun N : ℕ => (a N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ 2) := by
  sorry

/--
The sequence subtracts about half of the time: $S(N) / N \to \frac 1 2$.
This follows from Conjecture 7.3 (Corollary 7.4).
-/
@[category research open, AMS 11]
theorem recaman_subtraction_frequency :
    Tendsto (fun N : ℕ => (subtractions N : ℝ) / N) atTop (nhds (1 / 2)) := by
  sorry

/--
**Theorem 1.1 (b).** $\limsup a(N) / N^2 \le \frac 1 {14}$, in the form: for every $\varepsilon > 0$,
eventually $a(N) \le (\frac 1 {14} + \varepsilon) N^2$.
-/
@[category research solved, AMS 11]
theorem recaman_little_o.variants.limsup_le_one_div_fourteen (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (a N : ℝ) ≤ (1 / 14 + ε) * (N : ℝ) ^ 2 := by
  sorry

/-- **Theorem 1.1 (c).** At most half of the first $N$ steps are subtractions. -/
@[category research solved, AMS 11]
theorem recaman_subtraction_frequency.variants.le_half (N : ℕ) :
    2 * subtractions N ≤ N := by
  sorry

/--
**Theorem 1.1 (c).** $\liminf S(N) / N \ge \frac 3 7$, in the form: for every $\varepsilon > 0$,
eventually $S(N) \ge (\frac 3 7 - \varepsilon) N$.
-/
@[category research solved, AMS 11]
theorem recaman_subtraction_frequency.variants.liminf_ge_three_sevenths (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (3 / 7 - ε) * (N : ℝ) ≤ subtractions N := by
  sorry

end Arxiv.«2612.03291»
