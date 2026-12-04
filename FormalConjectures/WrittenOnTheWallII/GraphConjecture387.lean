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
# Written on the Wall II - Conjecture 387

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj387)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture387

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The upper median of the degree sequence $d_1 \le \dots \le d_n$: $d_{n/2+1}$ for even $n$
and $d_{(n+1)/2}$ for odd $n$. -/
noncomputable def upperMedianDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD (Fintype.card α / 2) 0

/-- The upper median as WOWII definition 68 states it: for odd $n$ the definition names
$d_{(n+1)/2+1}$. -/
noncomputable def upperMedianDegreeLiteral (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD ((Fintype.card α + 1) / 2) 0

/--
WOWII [Conjecture 387](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj387):

For a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le n - m + 1,$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$) and
$m$ is the upper median of the degree sequence.
-/
@[category research open, AMS 5]
theorem conjecture387 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    (G.kDominationNumber 2 : ℤ) ≤ Fintype.card α - upperMedianDegree G + 1 := by
  sorry

/--
WOWII Conjecture 387 with the median index of WOWII definition 68 for odd $n$:
$m = d_{(n+1)/2+1}$ instead of $d_{(n+1)/2}$.
-/
@[category research open, AMS 5]
theorem conjecture387.variants.literal (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    (G.kDominationNumber 2 : ℤ) ≤ Fintype.card α - upperMedianDegreeLiteral G + 1 := by
  sorry

end WrittenOnTheWallII.GraphConjecture387
