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
# Mathoverflow 519804: Domination, matching and minimum degree in triangle-free graphs

Let $G$ be a finite connected triangle-free graph on at least three vertices. Write $\gamma(G)$
for its domination number, $\nu(G)$ for its matching number and $\delta(G)$ for its minimum degree.
The question asks whether $\gamma(G)\le\nu(G)-\delta(G)+2$.
The inequality is stated in $\mathbb{R}$ to avoid truncation of natural-number subtraction.

*References:*
- [mathoverflow/519804](https://mathoverflow.net/questions/519804).
- Asked by [*Sylvain Le Coassin*](https://mathoverflow.net/users/606446/sylvain-le-coassin).
-/

@[expose] public section

namespace Mathoverflow519804

/-- Does every finite connected triangle-free graph on at least three vertices satisfy
$\gamma(G)\le\nu(G)-\delta(G)+2$? Every such graph is isomorphic to a graph on
$\mathrm{Fin}(n)$. -/
@[category research open, question, AMS 5]
theorem mathoverflow_519804 :
    ∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree 3 →
      (G.dominationNumber : ℝ) ≤ G.matchingNumber - (G.minDegree : ℝ) + 2 := by
  sorry

end Mathoverflow519804
