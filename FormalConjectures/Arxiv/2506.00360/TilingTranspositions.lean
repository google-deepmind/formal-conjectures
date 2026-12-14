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
# Tiling the symmetric group by transpositions

For nonempty subsets `X` and `Y` of a group `G`, the pair $(X, Y)$ is a tiling of `G` if every
element of `G` can be written uniquely as $x \cdot y$ with $x \in X$ and $y \in Y$. In 1966, Rothaus
and Thompson asked whether $S_n$ admits a tiling $(T_n, Y)$, where $T_n$ consists of the identity
and all transpositions. The paper proves a new necessary condition on `Y`, studies tilings by the
set $T_n^*$ of all transpositions, and conjectures that for $n \ge 4$ neither $T_n$ nor $T_n^*$
tiles $S_n$. The restriction $n \ge 4$ is needed: $T_3^*$ does tile $S_3$.

*Reference:* [arxiv/2506.00360](https://arxiv.org/abs/2506.00360)
**Tiling the symmetric group by transpositions**
by *Teng Fang and Binzhou Xia*
-/

@[expose] public section

namespace Arxiv.«2506.00360»

/-- $(X, Y)$ is a tiling of `G` if every element of `G` is uniquely of the form $x \cdot y$ with
$x \in X$ and $y \in Y$. -/
def IsTiling {G : Type*} [Group G] (X Y : Set G) : Prop :=
  ∀ g : G, ∃! p : G × G, p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 * p.2 = g

/-- The identity together with all transpositions of $S_n$. -/
def T (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  insert 1 {σ | σ.IsSwap}

/-- The set of all transpositions of $S_n$. -/
def Tstar (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {σ | σ.IsSwap}

/-- **Conjecture**: for $n \ge 4$ there is no subset `Y` of $S_n$ such that $(T_n, Y)$ is a tiling,
where $T_n$ is the identity together with all transpositions. -/
@[category research open, AMS 5 20]
theorem not_exists_tiling_T (n : ℕ) (hn : 4 ≤ n) :
    ¬ ∃ Y : Set (Equiv.Perm (Fin n)), IsTiling (T n) Y := by
  sorry

/-- **Conjecture**: for $n \ge 4$ there is no subset `Y` of $S_n$ such that $(T_n^*, Y)$ is a
tiling, where $T_n^*$ is the set of all transpositions. -/
@[category research open, AMS 5 20]
theorem not_exists_tiling_Tstar (n : ℕ) (hn : 4 ≤ n) :
    ¬ ∃ Y : Set (Equiv.Perm (Fin n)), IsTiling (Tstar n) Y := by
  sorry

end Arxiv.«2506.00360»
