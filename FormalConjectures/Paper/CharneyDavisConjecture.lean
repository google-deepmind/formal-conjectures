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
# The Charney–Davis conjecture (topological-sphere version)

A finite simplicial complex $\Delta$ is **flag** if it is the clique complex $\operatorname{Cl}(G)$
of a finite simple graph $G$ (its minimal non-faces have size $2$). For a $(2d - 1)$-dimensional
flag simplicial complex $\Delta$ with $f$-vector $(f_{-1}, f_0, \dots, f_{2d-1})$, where
$f_{k-1}$ is the number of $k$-cliques of $G$, the $h$-polynomial is
$$h(\Delta, t) = \sum_{k=0}^{2d} f_{k-1} (t - 1)^{2d - k}.$$
In particular, its value at $t = -1$ is
$$h(\Delta, -1) = \sum_{k=0}^{2d} (-2)^{2d - k} f_{k-1}.$$

In the introduction of [CD95], Charney and Davis conjectured that for every flag triangulation of
the $(2d - 1)$-dimensional topological sphere $S^{2d-1}$,
$$(-1)^d h(\Delta, -1) \ge 0.$$
(Sections 4 and 7.2 of [CD95] formulate the conjecture more generally for flag generalized homology
$(2d - 1)$-spheres; this file formalizes the topological-sphere version.)
This is a combinatorial analogue of the Hopf conjecture on the sign of the Euler characteristic of
even-dimensional nonpositively curved manifolds.

The case $d = 1$ ($S^1$) is elementary (a flag triangulation of $S^1$ is a cycle of length
$m \ge 4$, giving $(-1)^1 h(\Delta, -1) = m - 4 \ge 0$), and the case $d = 2$ ($S^3$) was proved
by Davis and Okun [DO01] using $\ell^2$-Betti numbers. The conjecture remains open for all
$d \ge 3$ (dimension $2d - 1 \ge 5$).

*References:*
* [CD95] R. Charney and M. Davis, *The Euler characteristic of a nonpositively curved, piecewise
  Euclidean manifold*, Pacific J. Math. 171 (1995), no. 1, 117–137 (Introduction, pp. 117–119).
  [PDF](https://msp.org/pjm/1995/171-1/pjm-v171-n1-p04-s.pdf)
* [DO01] M. W. Davis and B. Okun, *Vanishing theorems and conjectures for the $\ell^2$-homology of
  right-angled Coxeter groups*, Geom. Topol. 5 (2001), 7–74.
  [doi:10.2140/gt.2001.5.7](https://doi.org/10.2140/gt.2001.5.7)
* [Ga05] Ś. R. Gal, *Real root conjecture fails for five- and higher-dimensional spheres*,
  Discrete Comput. Geom. 34 (2005), no. 2, 269–284.
  [doi:10.1007/s00454-005-1171-5](https://doi.org/10.1007/s00454-005-1171-5)
-/

@[expose] public section

open SimpleGraph

namespace CharneyDavisConjecture

/--
The **geometric realization** $|\operatorname{Cl}(G)| \subseteq \mathbb{R}^V$ of the clique complex
(flag complex) of a finite simple graph $G$, consisting of convex combinations of vertices whose
support forms a clique in $G$.
-/
def CliqueComplexRealization {V : Type*} [Fintype V] (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ G.IsClique {v | 0 < x v}}

/--
The value $h(\operatorname{Cl}(G), -1) = \sum_{k=0}^{n} (-2)^{n - k} f_{k-1}$ of the
$h$-polynomial of the clique complex of $G$ at $t = -1$ (for an $(n - 1)$-dimensional complex),
where $f_{k-1}$ is the number of $k$-cliques of $G$.
-/
def hEvalNegOne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-2 : ℤ) ^ (n - k) * ((G.cliqueFinset k).card : ℤ)

/--
**The Charney–Davis conjecture (1995), topological-sphere version** ([CD95], Introduction).

For every $d \ge 1$ and every finite simple graph $G$ whose clique complex is homeomorphic to the
$(2d - 1)$-dimensional sphere $S^{2d-1}$,
$$(-1)^d h(\operatorname{Cl}(G), -1) \ge 0.$$
Known for $d = 1$ ($S^1$) and $d = 2$ ($S^3$, [DO01]); open for all $d \ge 3$.
-/
@[category research open, AMS 5 52 57]
theorem charney_davis_conjecture
    (d : ℕ) (hd : 1 ≤ d)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsphere : Nonempty (CliqueComplexRealization G ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * d))) 1)) :
    0 ≤ (-1 : ℤ) ^ d * hEvalNegOne G (2 * d) := by
  sorry

/-! ### Sanity checks -/

/--
The $1$-skeleton of the boundary of the $2$-dimensional cross-polytope ($K_{2,2} \cong C_4$,
`SimpleGraph.completeEquipartiteGraph 2 2`) achieves exact equality $h(\partial \beta_2, -1) = 0$
in the Charney–Davis conjecture for $d = 1$.
-/
@[category test, AMS 5 52]
theorem hEvalNegOne_crossPolytope_two :
    hEvalNegOne (SimpleGraph.completeEquipartiteGraph 2 2) 2 = 0 := by
  decide

/--
The $5$-cycle $C_5$ is a flag triangulation of $S^1$ ($d = 1$) satisfying the Charney–Davis
inequality strictly: $(-1)^1 h(C_5, -1) = 1 > 0$.
-/
@[category test, AMS 5]
theorem hEvalNegOne_cycle5 :
    let C5 : SimpleGraph (Fin 5) :=
      { Adj := fun i j => j - i = 1 ∨ i - j = 1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun i h => by rcases h with h | h <;> simp at h⟩ }
    haveI : DecidableRel C5.Adj := fun i j => inferInstanceAs (Decidable (j - i = 1 ∨ i - j = 1))
    (-1 : ℤ) ^ 1 * hEvalNegOne C5 2 = 1 := by
  decide

end CharneyDavisConjecture
