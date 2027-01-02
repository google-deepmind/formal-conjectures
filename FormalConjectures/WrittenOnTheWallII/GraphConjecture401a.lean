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
# Written on the Wall II - Conjecture 401a

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open. Zixuan He refuted it in a
preprint: [doi:10.5281/zenodo.24665964](https://doi.org/10.5281/zenodo.24665964).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture401a

open SimpleGraph

/--
WOWII [Conjecture 401a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le 1 + \left\lfloor \frac{T}{\mathrm{disp}_{\mathrm{avg}}} \right\rfloor,$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$), $T = \max_v \mathrm{Tdist}(v)$ where
$\mathrm{Tdist}(v)$ is the sum of the distances from $v$ to all vertices, and
$\mathrm{disp}_{\mathrm{avg}}$ is the average over $v$ of the number of distinct degrees among
the neighbours of $v$.

The claim is false: Zixuan He gave a counterexample on 19 vertices. It is a clique
$h_1, \dots, h_6$, vertices $a_j$ adjacent to $h_1, \dots, h_j$ for $2 \le j \le 6$, and eight
leaves adjacent to $h_1$. Here $\gamma_2 = 10$, $T = 35$ and $\mathrm{disp}_{\mathrm{avg}} = 74/19$,
so the right side is $9$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000239"]
theorem conjecture401a :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Tmax := Finset.univ.sup fun v => ∑ w, G.dist v w
      let disp : α → ℕ := fun v => ((G.neighborFinset v).image fun w => G.degree w).card
      (G.kDominationNumber 2 : ℤ) ≤
        1 + ⌊(Tmax : ℝ) / ((∑ v, disp v : ℕ) / (Fintype.card α : ℝ))⌋ := by
  sorry

end WrittenOnTheWallII.GraphConjecture401a
