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
# The Dicks–Dunwoody almost stability theorem for closed permutation groups

*Reference:* [mathoverflow/231710](https://mathoverflow.net/questions/231710)
asked by user [*Colin Reid*](https://mathoverflow.net/users/4053/colin-reid)

Dicks and Dunwoody (*Groups acting on graphs*, 1989) prove the almost stability theorem: let a
group $G$ act on a set $E$, let $E' \subseteq E$, and let $V$ be the set of all $A \subseteq E$ with
$A \mathbin{\triangle} E'$ finite. If $G$ has finite stabilisers on $E$ and preserves $V$, then $G$
acts on a tree with vertex set $V$ (with the given action) with finite edge stabilisers. The
question asks: if $G$ is a closed subgroup of $\mathrm{Sym}(E)$ for the topology of pointwise
convergence, does the theorem still hold with "finite" replaced throughout by "compact"?

Conventions:
* $E$ carries the discrete topology and $G$ is a subgroup of `Equiv.Perm E`. The topology of
  pointwise convergence on $\mathrm{Sym}(E)$ is induced by `g ↦ ⇑g` into `E → E`; compactness and
  closedness in $\mathrm{Sym}(E)$ are expressed through this map.
* The tree is a `SimpleGraph` on $V$ that is a tree and is invariant under $G$. The stabiliser of
  an edge $\{u, v\}$ is the set of elements of $G$ fixing it setwise.
-/

@[expose] public section

namespace Mathoverflow231710

universe u

variable {E : Type*}

/-- The image of a set of permutations in the function space `E → E`. -/
def coeImg (S : Set (Equiv.Perm E)) : Set (E → E) :=
  (fun g : Equiv.Perm E => (g : E → E)) '' S

/-- A set of permutations is compact in the topology of pointwise convergence on `Sym(E)`. -/
def IsCompactPerm [TopologicalSpace E] (S : Set (Equiv.Perm E)) : Prop :=
  IsCompact (coeImg S)

/-- A subgroup of `Sym(E)` is closed in the topology of pointwise convergence on `Sym(E)`. -/
def IsClosedPerm [TopologicalSpace E] (G : Subgroup (Equiv.Perm E)) : Prop :=
  ∀ g : Equiv.Perm E, (g : E → E) ∈ closure (coeImg (G : Set (Equiv.Perm E))) → g ∈ G

/-- The set `V` of subsets of `E` almost equal to `E'` (finite symmetric difference). -/
def AlmostEq (E' : Set E) :=
  {A : Set E // (symmDiff A E').Finite}

/-- The stabiliser in `G` of the (unordered) edge `{u, v}`: elements fixing it setwise. -/
def edgeStab {E' : Set E} (G : Subgroup (Equiv.Perm E)) (u v : AlmostEq E') :
    Set (Equiv.Perm E) :=
  {g | g ∈ G ∧ ((⇑g '' u.1 = u.1 ∧ ⇑g '' v.1 = v.1) ∨ (⇑g '' u.1 = v.1 ∧ ⇑g '' v.1 = u.1))}

/-- Finite sets of permutations are compact. -/
@[category test, AMS 20]
theorem isCompactPerm_of_finite [TopologicalSpace E] {S : Set (Equiv.Perm E)} (hS : S.Finite) :
    IsCompactPerm S :=
  (hS.image _).isCompact

/--
Let $G$ be a closed subgroup of $\mathrm{Sym}(E)$ with compact point stabilisers, let
$E' \subseteq E$, and suppose $G$ preserves the set $V$ of subsets of $E$ almost equal to $E'$.
Does $G$ act on a tree with vertex set $V$ with compact edge stabilisers?
-/
@[category research open, question, AMS 20]
theorem exists_tree_compact_edgeStab :
    ∀ (E : Type u) [TopologicalSpace E] [DiscreteTopology E]
      (G : Subgroup (Equiv.Perm E)), IsClosedPerm G → ∀ E' : Set E,
      (∀ e : E, IsCompactPerm {g : Equiv.Perm E | g ∈ G ∧ g e = e}) →
      (∀ g ∈ G, (symmDiff (⇑g '' E') E').Finite) →
      ∃ T : SimpleGraph (AlmostEq E'), T.IsTree ∧
        (∀ g ∈ G, ∀ u v u' v' : AlmostEq E', u'.1 = ⇑g '' u.1 → v'.1 = ⇑g '' v.1 →
          T.Adj u v → T.Adj u' v') ∧
        ∀ u v : AlmostEq E', T.Adj u v → IsCompactPerm (edgeStab G u v) := by
  sorry

end Mathoverflow231710
