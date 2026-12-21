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
import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace Batch074

theorem partition :
    Infinite {n : ℕ | Prime n.fermatNumber} ∨
    Infinite {n : ℕ | ¬Prime n.fermatNumber} := by
  rw [Set.infinite_coe_iff, Set.infinite_coe_iff, ← Set.infinite_union]
  have e : {n : ℕ | Prime n.fermatNumber} ∪ {n : ℕ | ¬Prime n.fermatNumber} =
      Set.univ := by
    ext n
    exact iff_of_true (em (Prime n.fermatNumber)) (Set.mem_univ _)
  rw [e]
  exact Set.infinite_univ

theorem tail (h : ∀ n > 4, ¬Prime (Nat.fermatNumber n)) :
    ¬ Infinite {n : ℕ | Prime n.fermatNumber} ∧
      Infinite {n : ℕ | ¬Prime n.fermatNumber} := by
  have hn : ¬ Infinite {n : ℕ | Prime n.fermatNumber} := by
    rw [Set.infinite_coe_iff]
    intro hi
    apply hi
    apply (Set.finite_Iic (4 : ℕ)).subset
    intro n hp
    exact le_of_not_gt (fun hgt => h n hgt hp)
  exact ⟨hn, partition.resolve_left hn⟩

theorem unique_index {d m n : ℕ} (hd : d ≠ 1)
    (hm : d ^ 2 ∣ m.fermatNumber) (hn : d ∣ n.fermatNumber) : m = n := by
  by_contra h
  have hm' : d ∣ m.fermatNumber := dvd_trans (dvd_pow_self d (by decide : 2 ≠ 0)) hm
  exact hd (Nat.eq_one_of_dvd_coprimes (Nat.coprime_fermatNumber_fermatNumber h) hm' hn)

#print axioms partition
#print axioms tail
#print axioms unique_index
end Batch074
