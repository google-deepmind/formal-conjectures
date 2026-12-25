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
# Written on the Wall II - Conjecture 104

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture104

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 104](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \mathrm{rad}(G) + \lambda_{\max}(G) + |N_{\overline{G}}(S) \setminus S| - 1,$$
where $\alpha(G)$ is the independence number, $\mathrm{rad}(G)$ is the radius, $\lambda_{\max}(G)$
is the largest $\lambda(v)$, where $\lambda(v)$ is the independence number of the subgraph induced
by the neighbours of $v$, $S$ is the set of vertices of minimum degree in the complement
$\overline{G}$, and $N_{\overline{G}}(S)$ is the set of vertices adjacent in $\overline{G}$ to a
vertex of $S$. The statement assumes two vertices, since $K_1$ gives $1 \le -1$.

The claim is false. Take the vertices $0, \dots, 17$ and the edges $0\text{-}1$, $0\text{-}2$,
$0\text{-}3$, $1\text{-}4$, $1\text{-}5$, $2\text{-}6$, $2\text{-}7$, $3\text{-}8$, $3\text{-}9$,
$4\text{-}10$, $4\text{-}15$, $5\text{-}10$, $5\text{-}15$, $6\text{-}11$, $6\text{-}12$,
$7\text{-}11$, $7\text{-}12$, $8\text{-}13$, $8\text{-}14$, $9\text{-}13$, $9\text{-}14$,
$10\text{-}16$, $11\text{-}16$, $12\text{-}17$, $13\text{-}17$, $14\text{-}16$ and $15\text{-}17$.
This graph is cubic, so $S$ is the whole vertex set and $N_{\overline{G}}(S) \setminus S$ is empty.
Here $\alpha = 9$, $\mathrm{rad} = 4$ and $\lambda_{\max} = 3$, so the right side is $6$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000061"]
theorem conjecture104 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let S := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.minDegree
      let NS := Finset.univ.filter fun v => ∃ u ∈ S, Gᶜ.Adj u v
      (G.indepNum : ℤ) ≤
        G.radius.toNat + Finset.univ.sup (fun v => indepNeighborsCard G v) + (NS \ S).card - 1 := by
  sorry

end WrittenOnTheWallII.GraphConjecture104
