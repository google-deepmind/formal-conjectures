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
import FormalConjectures.Wikipedia.Mersenne

/-! Characterization of infinitude by failure of eventual stabilization. -/

namespace Batch092

open Mersenne

theorem jump (p : ℕ) :
    mersenneExponentCount (p+1) =
      mersenneExponentCount p + if (mersenne p).Prime then 1 else 0 := by
  unfold mersenneExponentCount
  rw [Nat.count_succ]

theorem infinite_iff :
    Set.Infinite {p : ℕ | (mersenne p).Prime} ↔
      ∀ N : ℕ, ∃ p ≥ N, mersenneExponentCount p < mersenneExponentCount (p+1) := by
  constructor
  · intro h N
    obtain ⟨p, hp, hn⟩ := h.exists_gt N
    refine ⟨p, hn.le, ?_⟩
    change (mersenne p).Prime at hp
    rw [jump, ite_eq_left hp]
    omega
  · intro h hf
    obtain ⟨N, hN⟩ := hf.bddAbove
    obtain ⟨p, hp, hj⟩ := h (N+1)
    by_cases hm : (mersenne p).Prime
    · have hle : p ≤ N := hN (show p ∈ {p : ℕ | (mersenne p).Prime} from hm)
      omega
    · rw [jump, ite_eq_right hm] at hj
      omega

#print axioms jump
#print axioms infinite_iff

end Batch092
