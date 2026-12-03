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
public import FormalConjectures.ErdosProblems.«1188»

/-!
# Tao's Optimization Constant 90a / maximum minimum modulus of a distinct covering system

A *distinct covering system* is a finite family of residue classes `a_i (mod n_i)` with
distinct moduli `n_i > 1` whose union is all of `ℤ`. `C90a` is the largest possible
minimum modulus `min_i n_i` among such systems.

Hough proved that the minimum modulus is uniformly bounded, and the strongest known
bounds are `44 ≤ C90a ≤ 615999`.

*References:*
- [Tao's Optimization Constant 90a](https://teorth.github.io/optimizationproblems/constants/90a.html)
- [H2015] Hough, B., *Solution of the minimum modulus problem for covering systems*,
  Ann. of Math. 181 (2015), 361--382.
- [BBMST2022] Balister, P., Bollobás, B., Morris, R., Sahasrabudhe, J., Tiba, M.,
  *On the Erdős covering problem: the density of the uncovered set*,
  Invent. Math. 228 (2022), 377--414.
- [O2014] Owens, T., *A covering system with minimum modulus 42*, MS thesis,
  Brigham Young University, 2014.
- [M2026] MacKenzie, G., *A covering system with minimum modulus 44*, Lean 4
  formalization (2026), unrefereed.
-/

@[expose] public section

namespace Constant90a

open Erdos1188

/-- A finite family of congruence classes is a distinct covering system if all classes are
valid, no two share a modulus, and every integer satisfies at least one class. -/
def IsDistinctCoveringSystem (S : Finset CongruenceClass) : Prop :=
  (∀ c ∈ S, ValidClass c) ∧ HasDistinctModuli S ∧ Covers S

/-- **Tao's Optimization Constant 90a**: the maximum, over all distinct covering systems, of
the smallest modulus occurring in the system. -/
@[optimization_constant "90a"]
noncomputable def C90 : ℕ :=
  sSup {m : ℕ | ∃ S : Finset CongruenceClass,
    IsDistinctCoveringSystem S ∧ ∀ c ∈ S, m ≤ c.1}

/-- The lower bound `44` of [M2026] (previous record `42` [O2014]). The [M2026] construction
is a machine-checked but unrefereed Lean 4 proof. -/
@[category research solved, AMS 11]
theorem c90_lower_bound : 44 ≤ C90 := by
  sorry

/-- The upper bound `615999`, i.e. `C90 < 616000`: [BBMST2022] rules out a distinct covering
system all of whose moduli are at least `616000`. -/
@[category research solved, AMS 11]
theorem c90_upper_bound : C90 ≤ 615999 := by
  sorry

def c90_eq.answer : ℕ := sorry

/-- What is the maximum minimum modulus of a distinct covering system? The known range is
`44 ≤ C90 ≤ 615999`. -/
@[category research open, question value, AMS 11]
theorem c90_eq : C90 = c90_eq.answer := by
  sorry

end Constant90a
