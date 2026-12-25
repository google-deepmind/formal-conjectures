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
# Jørgensen's conjecture

*References:*
- L. K. Jørgensen, *Contractions to $K_8$*, J. Graph Theory 18 (1994), 431–448.
- K. Kawarabayashi, S. Norine, R. Thomas and P. Wollan, *$K_6$ minors in large $6$-connected
  graphs*, J. Combin. Theory Ser. B 129 (2018), 158–203.
  [arXiv:1203.2192](https://arxiv.org/abs/1203.2192)
- [Open Problem Garden: Jørgensen's conjecture](https://openproblemgarden.org/category/jorgensen)

A graph is *apex* if deleting some single vertex makes it planar. Jørgensen conjectured that
every $6$-connected graph with no $K_6$ minor is apex. The conjecture is known for all
sufficiently large graphs (Kawarabayashi, Norine, Thomas and Wollan) and has been checked for
small orders, but it is open in general.

Planarity is expressed through straight-line drawings (`SimpleGraph.IsPlanar`), which is
equivalent to the usual topological notion for finite graphs by Fáry's theorem. A $K_6$ minor is
expressed via the shared minor-model predicate `SimpleGraph.IsMinor`.
-/

@[expose] public section

open EuclideanGeometry

namespace JorgensenConjecture

open SimpleGraph

/--
**Jørgensen's conjecture.** Every $6$-connected graph with no $K_6$ minor is apex.
-/
@[category research open, AMS 5]
theorem jorgensen_conjecture {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : IsKConnected G 6)
    (hminor : ¬ (⊤ : SimpleGraph (Fin 6)).IsMinor G) : G.IsApex := by
  sorry

/-! ### Sanity checks -/

/-- The edgeless graph on three vertices is planar. -/
@[category test, AMS 5]
theorem isPlanar_bot_fin_three : (⊥ : SimpleGraph (Fin 3)).IsPlanar :=
  isPlanar_bot (fun i => !₂[(i.val : ℝ), 0]) (by
    intro i j h
    have := congrArg (fun q : ℝ² => q 0) h
    exact Fin.ext (by simpa using this))

/-- The edgeless graph on three vertices is apex. -/
@[category test, AMS 5]
theorem isApex_bot_fin_three : (⊥ : SimpleGraph (Fin 3)).IsApex :=
  isPlanar_bot_fin_three.isApex

/-- $K_6$ has a $K_6$ minor, with singleton branch sets. -/
@[category test, AMS 5]
theorem isMinor_completeGraph_fin_six :
    (⊤ : SimpleGraph (Fin 6)).IsMinor (⊤ : SimpleGraph (Fin 6)) :=
  IsMinor.refl _

/-- $K_5$ has no $K_6$ minor. -/
@[category test, AMS 5]
theorem not_isMinor_completeGraph_fin_five :
    ¬ (⊤ : SimpleGraph (Fin 6)).IsMinor (⊤ : SimpleGraph (Fin 5)) :=
  not_isMinor_of_card_lt (by simp)

end JorgensenConjecture
