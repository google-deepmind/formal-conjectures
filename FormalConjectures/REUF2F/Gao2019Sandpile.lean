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
# Sandpile Groups of Cayley Graphs of F_2^r

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Jiyang Gao, Jared Marx-Kuo, Vaughan McDonald, and Chi Ho Yuen.
Origin: [University of Minnesota Twin Cities REU
2018](https://www-users.cse.umn.edu/~reiner/REU/REU.html).
Reference: J. Gao, J. Marx-Kuo, V. McDonald, and C. H. Yuen, *Sandpile Groups of Cayley Graphs
of F_2^r*, preprint; arXiv:1912.06919v3.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Gao2019Sandpile
/-- The hypercube: binary vectors adjacent when exactly one coordinate differs (Section 1). -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → ZMod 2) :=
  SimpleGraph.fromRel fun u v ↦ hammingDist u v = 1

open scoped Classical in
/-- The sandpile group: the torsion subgroup of the integral Laplacian cokernel (Section 1). -/
abbrev sandpile {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :=
  AddCommGroup.torsion ((V → ℤ) ⧸ LinearMap.range (Matrix.toLin' (G.lapMatrix ℤ)))

/-- **Conjecture 4.14**. The `n`-th descending invariant factor of the hypercube sandpile group
has the stated 2-adic valuation. -/
@[category research open, AMS 5 20]
theorem conjecture_4_14 (n : ℕ) (hn : 3 ≤ n) :
    ∃ (d : ℕ) (c : Fin d → ℕ) (hnd : n ≤ d),
      (∀ i, 1 < c i) ∧
      (∀ i j, i ≤ j → c j ∣ c i) ∧
      Nonempty (sandpile (hypercube n) ≃+ (∀ i, ZMod (c i))) ∧
      padicValNat 2 (c ⟨n - 1, by omega⟩) =
        max ((Finset.Icc 1 (n - 2)).sup fun x ↦ padicValNat 2 x + x)
          (padicValNat 2 (n - 1) + n - 3) := by
  sorry

end REUF2F.Gao2019Sandpile
