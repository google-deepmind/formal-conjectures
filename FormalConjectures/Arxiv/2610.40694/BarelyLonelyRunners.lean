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
# Barely lonely runners: sum triples among the speeds

For a finite set $V$ of positive integers, the *maximal loneliness* is
$$\mathrm{ML}(V) = \sup_{t \in \mathbb{R}} \min_{v \in V} \lVert v t \rVert,$$
where $\lVert x \rVert$ is the distance from $x$ to the nearest integer. The lonely runner
conjecture says that $\mathrm{ML}(V) \ge \frac{1}{n + 1}$ for $|V| = n$. Yi, Gill, Kim and Bu
study sets with $\mathrm{ML}(V) < \frac 1 n$ and conjecture that such a set contains a sum
triple. They prove this for $4 \le n \le 7$.

*Reference:* [arxiv/2610.40694](https://arxiv.org/abs/2610.40694)
**Barely lonely runners: four to seven speeds and short odd relations**
by *Hyunjun Yi, Karam Gill, Rayoon Kim, Bryan Bu*
-/

@[expose] public section

namespace Arxiv.«2610.40694»

/-- The distance from a real number to the nearest integer. -/
noncomputable def distNearestInt (x : ℝ) : ℝ := |x - round x|

/--
The maximal loneliness $\mathrm{ML}(V) = \sup_t \min_{v \in V} \lVert v t \rVert$ of a finite
set $V$ of positive integer speeds.
-/
noncomputable def maxLoneliness (V : Finset ℕ) : ℝ :=
  ⨆ t : ℝ, ⨅ v : V, distNearestInt ((v : ℝ) * t)

/--
**Conjecture 1.20.** Let $n \ge 4$. Every set of $n$ positive integers with
$\mathrm{ML} < \frac 1 n$ contains three distinct elements $a, b, c$ with $a + b = c$.
-/
@[category research open, AMS 5 11]
theorem barely_lonely_sum_triple (n : ℕ) (hn : 4 ≤ n) (V : Finset ℕ) (hV : V.card = n)
    (hpos : ∀ v ∈ V, 0 < v) (hML : maxLoneliness V < 1 / (n : ℝ)) :
    ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, a ≠ b ∧ a + b = c := by
  sorry

/--
The conjecture holds for $4 \le n \le 6$ (Proposition 20.1) and for $n = 7$ (Theorem 15.9).
-/
@[category research solved, AMS 5 11]
theorem barely_lonely_sum_triple.variants.up_to_seven (n : ℕ) (hn : 4 ≤ n) (hn7 : n ≤ 7)
    (V : Finset ℕ) (hV : V.card = n) (hpos : ∀ v ∈ V, 0 < v)
    (hML : maxLoneliness V < 1 / (n : ℝ)) :
    ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, a ≠ b ∧ a + b = c := by
  sorry

end Arxiv.«2610.40694»
