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
# Written on the Wall II - Conjecture 110

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture110

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 110](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \lfloor (\mathrm{residue}(G) + 1) \, \lambda_{\mathrm{avg}}(G) - 1 \rfloor,$$
where $\alpha(G)$ is the independence number, $\mathrm{residue}(G)$ is the Havel--Hakimi residue,
and $\lambda_{\mathrm{avg}}(G)$ is the average of $\lambda(v)$, where $\lambda(v)$ is the
independence number of the subgraph induced by the neighbours of $v$. The statement assumes two
vertices, since $K_1$ gives $1 \le -1$.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $0\text{-}4$, $0\text{-}6$,
$0\text{-}9$, $1\text{-}4$, $1\text{-}7$, $1\text{-}8$, $2\text{-}5$, $2\text{-}6$, $2\text{-}8$,
$3\text{-}5$, $3\text{-}7$, $3\text{-}9$, $4\text{-}6$, $4\text{-}7$, $4\text{-}8$, $4\text{-}9$,
$5\text{-}6$, $5\text{-}7$, $5\text{-}8$, $5\text{-}9$, $6\text{-}8$, $6\text{-}9$, $7\text{-}8$ and
$7\text{-}9$. Here $\alpha = 4$, $\mathrm{residue} = 2$ and $\lambda_{\mathrm{avg}} = 8/5$, so the
right side is $\lfloor 19/5 \rfloor = 3$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000061"]
theorem conjecture110 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let lamAvg := (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α
      (G.indepNum : ℤ) ≤ ⌊((residue G : ℝ) + 1) * lamAvg - 1⌋ := by
  sorry

end WrittenOnTheWallII.GraphConjecture110
