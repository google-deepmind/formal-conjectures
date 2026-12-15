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
# Written on the Wall II - Conjecture 389a

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture389a

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The $k$-th entry $d_k$ of the nondecreasing degree sequence $d_1 \le \dots \le d_n$,
for $1 \le k \le n$. -/
noncomputable def sortedDegree (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (degreeSequence G).getD (k - 1) 0

/--
WOWII [Conjecture 389a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le |M| \, (q + |A_2|) - 1,$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$), $M$ is the set of vertices whose degree
is the smallest mode of the degree sequence, $q$ is the first quartile of the degree sequence,
and $A_2$ is the set of vertices of degree at most two.

$|M|$ is the largest multiplicity of a degree, `degreeSequenceMultiplicity G`. WOWII definition 96
defines the first quartile as the entry $d_{n/4}$ and gives no rounding rule. This statement
assumes that $4$ divides $n$; the variants round the index down or up.
-/
@[category research open, AMS 5]
theorem conjecture389a (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) (h4 : 4 ∣ Fintype.card α) :
    let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
    (G.kDominationNumber 2 : ℤ) ≤
      degreeSequenceMultiplicity G * (sortedDegree G (Fintype.card α / 4) + A2.card) - 1 := by
  sorry

/--
WOWII Conjecture 389a for every $n > 2$, with the first quartile $q = d_k$ for
$k = \max(1, \lfloor n/4 \rfloor)$.

This variant is false. A counterexample is the connected graph on $11$ vertices with graph6 code
`J??FFfwt{__` and degree sequence $1, 1, 3, 3, 4, 4, 5, 5, 6, 6, 8$. Here $k = 2$, $q = d_2 = 1$,
$|A_2| = 2$ and the largest degree multiplicity is $2$, so the right-hand side is
$2 \cdot (1 + 2) - 1 = 5$, while $\gamma_2 = 6$. Found by Juan Oliver. A separate exhaustive
search found no counterexample on at most $10$ vertices; see
[issue #10188](https://github.com/google-deepmind/formal-conjectures/issues/10188).
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000020"]
theorem conjecture389a.variants.floor :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
      (G.kDominationNumber 2 : ℤ) ≤ degreeSequenceMultiplicity G *
        (sortedDegree G (max 1 (Fintype.card α / 4)) + A2.card) - 1 := by
  sorry

/--
WOWII Conjecture 389a for every $n > 2$, with the first quartile $q = d_{\lceil n/4 \rceil}$.
-/
@[category research open, AMS 5]
theorem conjecture389a.variants.ceil (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 2 < Fintype.card α) :
    let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
    (G.kDominationNumber 2 : ℤ) ≤ degreeSequenceMultiplicity G *
      (sortedDegree G ((Fintype.card α + 3) / 4) + A2.card) - 1 := by
  sorry

end WrittenOnTheWallII.GraphConjecture389a
