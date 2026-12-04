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
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj389a)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture389a

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The first quartile of the degree sequence $d_1 \le \dots \le d_n$, read as
$d_{\lceil n/4 \rceil}$. -/
noncomputable def firstQuartileDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD ((Fintype.card α + 3) / 4 - 1) 0

/--
WOWII [Conjecture 389a](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj389a):

For a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le |M| \, (q + |A_2|) - 1,$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$), $M$ is the set of
vertices whose degree is the smallest mode of the degree sequence, $q$ is the first quartile
of the degree sequence, and $A_2$ is the set of vertices of degree at most two.

$|M|$ is the largest multiplicity of a degree, `degreeSequenceMultiplicity G`. WOWII defines the
first quartile as the $d_{n/4}$ degree; for $n$ not divisible by $4$ the index is rounded up.
-/

@[category research open, AMS 5]
theorem conjecture389a (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
    (G.kDominationNumber 2 : ℤ) ≤
      degreeSequenceMultiplicity G * (firstQuartileDegree G + A2.card) - 1 := by
  sorry

end WrittenOnTheWallII.GraphConjecture389a
