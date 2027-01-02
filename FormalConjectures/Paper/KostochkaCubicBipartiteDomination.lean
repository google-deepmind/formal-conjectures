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
# Kostochka's conjecture on domination in cubic bipartite graphs

Reed conjectured in 1996 that every connected cubic graph of order $n$ has domination number at
most $\lceil n/3 \rceil$. This was disproved by Kostochka and Stodolsky for graphs of
connectivity one, and by Kelmans for $2$-connected cubic graphs. Kostochka asked in 2009
whether the bound $\gamma(G) \le n/3$ holds for every cubic bipartite graph $G$ of order $n$.

In November 2026, Cheng, Shen and Zhang proved Verstraëte's conjecture that cubic graphs of
girth at least six satisfy $\gamma(G) \le n/3$, which settles the $C_4$-free case of Kostochka's
conjecture. The conjecture for cubic bipartite graphs containing $4$-cycles remains open.

*References:*
* [CSZ26] Cheng, K., Shen, C. and Zhang, L. (2026). "A one-third bound for domination in cubic
  graphs of girth at least six."
  [arXiv:2611.30512](https://arxiv.org/abs/2611.30512)
* [DH24] Dorbec, P. and Henning, M. A. "The $1/3$-conjectures for domination in cubic graphs."
  [arXiv:2401.17820](https://arxiv.org/abs/2401.17820)
* [Ke06] Kelmans, A. (2006). "Counterexamples to the cubic graph domination conjecture."
  [arXiv:math/0607512](https://arxiv.org/abs/math/0607512)
-/

@[expose] public section

open SimpleGraph

namespace KostochkaCubicBipartiteDomination

/--
**Kostochka's conjecture (2009).**

Every cubic bipartite graph $G$ of order $n$ has domination number at most $n/3$, that is,
$3 \gamma(G) \le n$.
-/
@[category research open, AMS 5]
theorem kostochka_cubic_bipartite_domination :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → G.IsBipartite →
      3 * G.dominationNumber ≤ Fintype.card V := by
  sorry


/-- The complete bipartite graph $K_{3,3}$. -/
abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)

instance : DecidableRel K33.Adj := by unfold K33 completeBipartiteGraph; infer_instance

/-- $K_{3,3}$ is cubic. -/
@[category test, AMS 5]
theorem K33_isRegularOfDegree : K33.IsRegularOfDegree 3 := by
  intro v
  revert v
  decide

/-- $K_{3,3}$ is bipartite. -/
@[category test, AMS 5]
theorem K33_isBipartite : K33.IsBipartite :=
  ⟨Sum.elim (fun _ => 0) (fun _ => 1), by
    rintro (a | a) (b | b) h <;> simp_all [K33, completeBipartiteGraph]⟩

/-- The two vertices $(\mathrm{inl}\,0)$ and $(\mathrm{inr}\,0)$ dominate $K_{3,3}$, so its
domination number is at most $2$ and $3\,\gamma(K_{3,3}) \le 6 = |V(K_{3,3})|$. -/
@[category test, AMS 5]
theorem K33_domination : 3 * K33.dominationNumber ≤ Fintype.card (Fin 3 ⊕ Fin 3) := by
  have hdom : K33.IsDominating ({Sum.inl 0, Sum.inr 0} : Finset (Fin 3 ⊕ Fin 3)) := by
    intro v
    rcases v with a | a
    · exact Or.inr ⟨Sum.inr 0, by simp, by simp [K33, completeBipartiteGraph]⟩
    · exact Or.inr ⟨Sum.inl 0, by simp, by simp [K33, completeBipartiteGraph]⟩
  have hle : K33.dominationNumber ≤ 2 := by
    refine (dominationNumber_le_of_isDominating K33 {Sum.inl 0, Sum.inr 0} hdom).trans ?_
    simp
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

end KostochkaCubicBipartiteDomination
