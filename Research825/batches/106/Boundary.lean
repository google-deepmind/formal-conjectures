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
import FormalConjectures.Wikipedia.SelfAvoidingWalk

/-! Boundary cases using only walk definitions. -/

namespace Batch106
open SelfAvoidingWalk Filter
open scoped Topology

theorem emptyWalk {V : Type*} (G : SimpleGraph V) (v : V) :
    numSAWFrom G v 0 = 1 := by
  have he : {p : Σ u, G.Walk v u | p.2.IsPath ∧ p.2.length = 0} =
      {⟨v, .nil⟩} := by
    ext p
    obtain ⟨u, p⟩ := p
    cases p <;> simp [SimpleGraph.Walk.isPath_def]
    rintro rfl
    simp
  rw [numSAWFrom, he, Set.ncard_singleton]

theorem isolated (n : ℕ) (hn : 0 < n) : cN 0 n = 0 := by
  let G := integerLattice 0
  let v : Fin 0 → ℤ := 0
  have he : {p : Σ u, G.Walk v u | p.2.IsPath ∧ p.2.length = n} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ⟨u, p⟩ ⟨_, hp⟩
    cases p with
    | nil => exact hn.ne hp
    | cons h _ => exact Fin.elim0 (integerLattice_adj.mp h).choose
  exact show numSAWFrom G v n = 0 by rw [numSAWFrom, he, Set.ncard_empty]

theorem zeroConstant : connectiveConstant (integerLattice 0) 0 = 0 := by
  change limUnder atTop (fun n : ℕ => (cN 0 n : ℝ) ^ (1 / (n : ℝ))) = 0
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [isolated n hn, Nat.cast_zero, Real.zero_rpow (by positivity)]

#print axioms emptyWalk
#print axioms isolated
#print axioms zeroConstant
end Batch106
