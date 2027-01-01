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
# Jacobi-Trudi determinants over finite fields

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Ben Anzis, Shuli Chen, Yibo Gao, Jesse Kim, Zhaoqi Li, and Rebecca Patrias.
Origin: [University of Minnesota Twin Cities REU
2016](https://www-users.cse.umn.edu/~reiner/REU/REU.html).
Reference: B. Anzis, S. Chen, Y. Gao, J. Kim, Z. Li, and R. Patrias, *Jacobi-Trudi determinants
over finite fields*, Ann. Comb. **22** (2018), 447-489; arXiv:1611.00216v1.
-/

@[expose] public section

namespace REUF2F.Anzis2018Jacobi
/-- The Jacobi-Trudi matrix, with `h` listing the values of `h_1, h_2, ...` (Definition 2.3).
Entries beyond the supplied finite list are zero. -/
def jacobiTrudi {R : Type*} [CommRing R] (lam : YoungDiagram) (h : List R) :
    Matrix (Fin (lam.colLen 0)) (Fin (lam.colLen 0)) R :=
  fun i j ↦
    let m : ℤ := (lam.rowLen i : ℤ) - (i.val : ℤ) + (j.val : ℤ)
    if m < 0 then 0 else if m = 0 then 1 else h.getD (m.toNat - 1) 0

/-- **Conjecture 5.10** (p. 15). The vanishing probability of a Schur function under uniform
finite-field specialization is at most the singularity probability of a uniformly random square
matrix with as many rows as the partition. -/
@[category research open, AMS 5 15]
theorem conjecture_5_10 (K : Type*) [Field K] [Fintype K]
    (lam : YoungDiagram) (hlam : lam.cells.Nonempty) :
    (Nat.card {x : Fin (lam.rowLen 0 + lam.colLen 0 - 1) → K //
        (jacobiTrudi lam (List.ofFn x)).det = 0} : ℚ) /
        (Fintype.card K : ℚ) ^ (lam.rowLen 0 + lam.colLen 0 - 1) ≤
      1 - (Nat.card (Matrix.GeneralLinearGroup (Fin (lam.colLen 0)) K) : ℚ) /
        (Fintype.card K : ℚ) ^ (lam.colLen 0 ^ 2) := by
  sorry

end REUF2F.Anzis2018Jacobi
