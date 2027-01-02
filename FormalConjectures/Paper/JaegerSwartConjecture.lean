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
# The Jaeger–Swart conjecture

Jaeger and Swart conjectured that every snark has cyclic edge-connectivity at most `6`.
The companion girth conjecture, that every snark has girth at most `6`, was disproved by
Kochol in 1996. The cyclic-connectivity statement remains open.

*References:*
* [JS80] Jaeger, F. and Swart, T. (1980). "Conjecture 1 and Conjecture 2."
  *Ann. Discrete Math.* 9, p. 305.
* [Ko96] Kochol, M. (1996). "Snarks without small cycles."
  *J. Combin. Theory Ser. B* 67, pp. 34--47.
* [MM26] Máčajová, E. and Mazák, J. (2026). "On covering cubic graphs with three perfect
  matchings." arXiv:2509.05501v2.
* [MRS25] Mazák, J., Rajník, J. and Škoviera, M. (2025). "Strictly critical snarks with
  girth or cyclic connectivity equal to 6." *Discrete Math.* 348, 114827.
  arXiv:2406.16618.
-/

@[expose] public section

open SimpleGraph

namespace JaegerSwartConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A **snark** is a finite simple connected cubic graph of girth at least `5` that is
cyclically `4`-edge-connected and has chromatic index `4`. -/
def IsSnark (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ G.IsRegularOfDegree 3 ∧ 5 ≤ G.girth ∧
    SimpleGraph.IsCyclicallyEdgeConnected G 4 ∧ G.chromaticIndex = 4

/--
**The Jaeger–Swart conjecture (1980).**

Every snark has cyclic edge-connectivity at most `6`.

*Reference:* [JS80, Conjecture 2].
-/
@[category research open, AMS 5]
theorem jaeger_swart_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsSnark G → SimpleGraph.cyclicEdgeConnectivity G ≤ 6 := by
  sorry

/-- The Petersen graph is cubic. -/
@[category test, AMS 5]
theorem isCubic_petersenGraph : petersenGraph.IsRegularOfDegree 3 :=
  petersenGraph_degree

/-- The complete graph `K_4` is not a snark, because its girth is `3`. -/
@[category test, AMS 5]
theorem not_isSnark_completeGraph_four :
    ¬ IsSnark (completeGraph (Fin 4)) := by
  intro h
  have hgirth : (completeGraph (Fin 4)).girth = 3 := by
    rw [completeGraph_eq_top]
    refine girth_top ?_
    simp [ENat.card_eq_coe_fintype_card]
    decide
  have : 5 ≤ 3 := hgirth ▸ h.2.2.1
  omega

omit [DecidableEq V] in
/-- Every snark is cyclically `4`-edge-connected, so its cyclic edge-connectivity is at
least `4`. -/
@[category test, AMS 5]
theorem IsSnark.four_le_cyclicEdgeConnectivity {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSnark G) : (4 : ℕ∞) ≤ SimpleGraph.cyclicEdgeConnectivity G := by
  refine le_sInf ?_
  rintro n ⟨S, hS, rfl⟩
  exact_mod_cast hG.2.2.2.1 S hS

end JaegerSwartConjecture
