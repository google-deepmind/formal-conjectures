/-
Copyright 2027 The Formal Conjectures Authors.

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
# Multiplicity-free gonality on graphs

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Frances Dean, Max Everett, and Ralph Morrison.
Origin: [Williams College SMALL REU 2018 and 2020](https://math.williams.edu/small/).
Reference: F. Dean, M. Everett, and R. Morrison, *Multiplicity-free gonality on graphs*,
Electron. J. Graph Theory Appl. **11** (2023), no. 2, 357-380; doi:10.5614/ejgta.2023.11.2.2;
arXiv:2107.12955v1.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Dean2023Multiplicity
open Finset

open scoped Classical in
/-- Linear equivalence of divisors: their difference lies in the integer column image of the
Laplacian (Section 2).

The Laplacian counts edge occurrences, so parallel edges are retained. -/
def DivisorEquivalent {V E : Type*} {G : Graph V E} [Fintype G.vertexSet] [Fintype G.edgeSet]
    (D D' : G.vertexSet → ℤ) : Prop :=
  ∃ z : G.vertexSet → ℤ,
    D - D' = (Matrix.of fun x y : G.vertexSet ↦
      if x = y then (#{e : G.edgeSet | G.Inc e.val x.val} : ℤ)
      else -(#{e : G.edgeSet | G.IsLink e.val x.val y.val} : ℤ)).mulVec z

/-- The divisorial gonality: the minimum degree of a divisor of positive rank (Section 2).

Positive rank is encoded as every vertex carrying a chip in some effective equivalent divisor. -/
def gonality {V E : Type*} (G : Graph V E) [Fintype G.vertexSet] [Fintype G.edgeSet] : ℤ :=
  sInf {degree : ℤ | ∃ D : G.vertexSet → ℤ,
    (∀ v, ∃ D' : G.vertexSet → ℤ, (∀ w, 0 ≤ D' w) ∧ 1 ≤ D' v ∧ DivisorEquivalent D D') ∧
      ∑ v, D v = degree}

/-- The multiplicity-free gonality: the minimum degree of a positive-rank divisor with every
coefficient `0` or `1` (Section 2). -/
def multiplicityFreeGonality {V E : Type*} (G : Graph V E) [Fintype G.vertexSet]
    [Fintype G.edgeSet] : ℤ :=
  sInf {degree : ℤ | ∃ D : G.vertexSet → ℤ,
    (∀ v, 0 ≤ D v ∧ D v ≤ 1) ∧
      (∀ v, ∃ D' : G.vertexSet → ℤ, (∀ w, 0 ≤ D' w) ∧ 1 ≤ D' v ∧ DivisorEquivalent D D') ∧
      ∑ v, D v = degree}

open scoped Classical in
/-- **Question 5.9** (Section 5.4, arXiv v1 p. 15). Some 3-regular graph has gonality strictly
less than its multiplicity-free gonality.

Graphs are finite connected loopless multigraphs, and 3-regularity counts incident edges rather
than neighbours. -/
@[category research open, AMS 5]
theorem question_5_9 :
    ∃ n m : ℕ, ∃ G : Graph (Fin n) (Fin m),
      G.Loopless ∧ G.toSimpleGraph.Connected ∧
        (∀ v : G.vertexSet, #{e : G.edgeSet | G.Inc e.val v.val} = 3) ∧
        gonality G < multiplicityFreeGonality G := by
  sorry

end REUF2F.Dean2023Multiplicity
