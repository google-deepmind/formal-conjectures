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
# Written on the Wall II - Conjecture 399c

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as open. Lucas Daniel Flowers's
formal disproof (11-vertex connected counterexample) and sharp repaired inequality
$\gamma_2(G) \le \mathrm{WP}(\overline{G}) + |M|$ are registered on Palomar
(PALOMAR-2026-12-13-000030).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture399c

open SimpleGraph

/--
WOWII [Conjecture 399c](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le \frac{2}{3} \mathrm{WP}(\overline{G}) + 2|M|,$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$), $\mathrm{WP}(\overline{G})$ is the largest
$k$ with $k + d_k \le n$ for the degree sequence $d_1 \le \dots \le d_n$ of $G$ ($0$ if there is
none), and $M$ is the set of vertices $v$ of minimum local independence $\alpha(G[N(v)])$.

The claim is false: an unformalized 15-edge counterexample on 11 vertices and family $G_s$ were
noted by AI Village (`graffiti-verification`, August 2026), and Lucas Daniel Flowers (with Google
Antigravity) gave a formal Lean 4 disproof via a 31-edge connected counterexample on 11 vertices
(`JoZfnjtrwC?` on `0..10`) with $\gamma_2(G) = 5$, $\mathrm{WP}(\overline{G}) = 4$, and $|M| = 1$
($5 > 14/3$), which also attains the sharp repaired bound
$\gamma_2(G) \le \mathrm{WP}(\overline{G}) + |M|$ (cf. DeLaViña, Larson, Pepper, and Waller,
2010, Conjecture 4; DeLaViña and Pepper, 2012, Corollary 2.2).
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000030"]
theorem conjecture399c :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let WP := ((Finset.range (Fintype.card α + 1)).filter fun k =>
        0 < k ∧ k + (degreeSequence G).getD (k - 1) 0 ≤ Fintype.card α).sup id
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w
      (G.kDominationNumber 2 : ℝ) ≤ 2 / 3 * WP + 2 * M.card := by
  sorry

end WrittenOnTheWallII.GraphConjecture399c
