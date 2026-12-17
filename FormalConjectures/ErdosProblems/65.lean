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
# Erdős Problem 65

*References:*
- [erdosproblems.com/65](https://www.erdosproblems.com/65)
- [GKS84] Gyárfás, A., Komlós, J. and Szemerédi, E., On the distribution of cycle lengths in graphs.
  J. Graph Theory (1984), 441-462.
- [GPSV85] Gyárfás, A., Prömel, H. J., Szemerédi, E. and Voigt, B., On the sum of the reciprocals
  of cycle lengths in sparse graphs. Combinatorica (1985), 41-52.
- [LiMo20] Liu, H. and Montgomery, R., A solution to Erdős and Hajnal's odd cycle problem.
  arXiv:2010.15802 (2020).
- [MMPS26] Montgomery, R., Milojević, A., Pokrovskiy, A. and Sudakov, B., *Minimising the harmonic
  sum of cycle lengths* (2026). [arXiv:2609.26401](https://arxiv.org/abs/2609.26401)
-/

@[expose] public section

namespace Erdos65

/--
Let $G$ be a graph with $n$ vertices and $kn$ edges, and $a_1<a_2<\cdots$ be the lengths of
cycles in $G$. Assume $n>0$. Is it true that
$$\sum\frac{1}{a_i}\gg \log k?$$

Gyárfás, Komlós, and Szemerédi [GKS84] have proved that this sum is $\gg \log k$, so that only
the second question remains.

The bound is stated for all sufficiently large $k$: [GKS84, Theorem 4'] proves it for $k \geq b$,
where $b$ is a constant. The case of $k$ slightly larger than $1$ is a separate problem, studied
in [GPSV85].
-/
@[category research solved, question, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000048&version=1"]
theorem erdos_65.parts.i :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℝ in Filter.atTop,
      ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
        0 < n →
        Fintype.card V = n →
        (G.edgeSet.ncard : ℝ) = k * n →
        (∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a) ≥ c * Real.log k := by
  sorry

/--
Is the sum $\sum\frac{1}{a_i}$ minimised when $G$ is a complete bipartite graph?

Write $a$ for the size of the smaller part of the complete bipartite graph. For sufficiently
large $a$, [MMPS26] reports the lower bound $\sum_{\ell=2}^a 1/(2\ell)$ whenever $n \ge 2a$ and
$e(G) > (a-1)(n-a+1)$. This applies here since $a(n-a)-(a-1)(n-a+1)=n-2a+1>0$. The parameter
$a$ is an integer, whereas the density $k$ in this statement is $a(n-a)/n$.

This problem is #65 in Extremal Graph Theory in the graphs problem collection.
-/
@[category research open, question, AMS 5]
theorem erdos_65.parts.ii :
    ∀ (k : ℝ) (hk : 0 < k),
      ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
        0 < n →
        Fintype.card V = n →
        (G.edgeSet.ncard : ℝ) = k * n →
        ∀ (A B : Type) [Fintype A] [Fintype B],
          Fintype.card (A ⊕ B) = n →
          ((completeBipartiteGraph A B).edgeSet.ncard : ℝ) = k * n →
          (∑ᶠ a ∈ (completeBipartiteGraph A B).cycleLengths, (1 : ℝ) / a) ≤
            (∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a) := by
  sorry

/--
Liu and Montgomery [LiMo20, Corollary 1.2] have proved the asymptotically sharp lower bound of
$\geq (\tfrac{1}{2}-o(1))\log k$.
-/
@[category research solved, AMS 5]
theorem erdos_65.variants.liu_montgomery :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℝ in Filter.atTop,
      ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
        0 < n →
        Fintype.card V = n →
        (G.edgeSet.ncard : ℝ) = k * n →
        (∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a) ≥ (1 / 2 - ε) * Real.log k := by
  sorry

-- TODO: Add variants of the problem.

end Erdos65
