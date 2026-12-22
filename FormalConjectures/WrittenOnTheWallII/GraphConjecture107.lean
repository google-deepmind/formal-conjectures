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
# Written on the Wall II - Conjecture 107

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 13 December 2026) lists this conjecture as closed by a counterexample.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture107

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 107](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$,
$$\alpha(G) \le \max_v \mathrm{dist}_{\mathrm{even}}(v) \cdot
\left\lceil \tfrac{1}{2} \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil,$$
where $\alpha(G)$ is the independence number, $\mathrm{dist}_{\mathrm{even}}(v)$ is the number of
vertices at even distance from $v$ (including $v$), $B$ is the periphery (the vertices of largest
eccentricity) and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the positive distances
$d(b, v)$ over ordered pairs with $b \in B$. The statement assumes two vertices, since $K_1$ gives
$1 \le 0$.

The claim is false. Take the vertices $0, \dots, 9$ and the edges $0\text{-}6$, $1\text{-}6$,
$2\text{-}7$, $2\text{-}8$, $2\text{-}9$, $3\text{-}7$, $3\text{-}8$, $3\text{-}9$, $4\text{-}7$,
$4\text{-}8$, $4\text{-}9$, $5\text{-}9$, $6\text{-}7$, $6\text{-}8$ and $6\text{-}9$. Here
$\alpha = 6$, $\max_v \mathrm{dist}_{\mathrm{even}}(v) = 5$ and
$\mathrm{dist}_{\mathrm{avg}}(B, V) = 2$, so the right side is $5$.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://github.com/ysf/lean-proofs/blob/91892476a309f373229a6058c90970dbb94041e5/LeanProofs/WOWII107.lean#L189"]
theorem conjecture107 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      (G.indepNum : ℤ) ≤ Finset.univ.sup (fun v => G.distEven v) * ⌈avgB / 2⌉ := by
  sorry

end WrittenOnTheWallII.GraphConjecture107
