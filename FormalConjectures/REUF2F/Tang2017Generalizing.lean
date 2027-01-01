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
# Generalizing Rules of Three

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Ewin Tang.
Origin: [University of Minnesota Twin Cities REU
2017](https://www-users.cse.umn.edu/~reiner/REU/REU.html).
Reference: E. Tang, *Generalizing Rules of Three*, University of Minnesota REU report, 2017.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Tang2017Generalizing
/-- The one-row Schur Q-function with hook reading: decreasing elementary factors followed by
increasing complete-homogeneous factors (Section 3.1). -/
def schurQ {R : Type*} [Ring R] {N : ℕ} (x : Fin N → R)
    (S : Finset (Fin N)) (k : ℕ) : R :=
  PowerSeries.coeff k
    (((S.sort (· ≥ ·)).map (fun i ↦
      (1 : PowerSeries R) + PowerSeries.C (x i) * PowerSeries.X)).prod *
     ((S.sort (· ≤ ·)).map (fun i ↦
      PowerSeries.invOfUnit
        ((1 : PowerSeries R) - PowerSeries.C (x i) * PowerSeries.X) 1)).prod)

/-- **Conjecture 3.1**. All hook-reading Q-functions of two alphabets commute on every common
subalphabet exactly when the degree-one commutations hold. -/
@[category research open, AMS 12 13]
theorem conjecture_3_1 {R : Type*} [Ring R] {N : ℕ} (x y : Fin N → R) :
    (∀ (S : Finset (Fin N)) (k l : ℕ), Commute (schurQ x S k) (schurQ y S l)) ↔
      (∀ (S : Finset (Fin N)) (k l : ℕ), k = 1 ∨ l = 1 →
        Commute (schurQ x S k) (schurQ y S l)) := by
  sorry

end REUF2F.Tang2017Generalizing
