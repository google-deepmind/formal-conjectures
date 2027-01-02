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
# Binary cyclic covering sequences for one deletion

* H. Pham, H. Ta and V. K. Vu,
  [Covering Sequences for Insertions or Deletions](https://arxiv.org/abs/2612.22538),
  Sections 2, 4 and 6.
-/

@[expose] public section

namespace Arxiv.«2612.22538»

/-- Every binary target of length $k$ results from deleting one position in a cyclic
window of length $k+1$. The start and the skipped position may depend on the target. -/
def CoversByDeletion (k : ℕ) {p : ℕ} (w : Fin p → Bool) : Prop :=
  ∀ y : Fin k → Bool, ∃ (a : Fin p) (d : Fin (k + 1)), ∀ i : Fin k,
    w ⟨(a.val + (d.succAbove i).val) % p, Nat.mod_lt _ (Fin.pos a)⟩ = y i

/-- Covering positive-length targets requires both symbols, even with wraparound. -/
@[category test, AMS 5 94]
theorem surjective_of_covers {k p : ℕ} {w : Fin p → Bool} (hk : 0 < k)
    (h : CoversByDeletion k w) : Function.Surjective w := by
  intro b
  obtain ⟨a, d, hw⟩ := h (fun _ => b)
  exact ⟨_, hw ⟨0, hk⟩⟩

/-- The leading constant for one deletion over a binary alphabet. -/
def binary_deletion_constant.answer : ℝ := sorry

/-- Determine $B_D$ for $q=2$ and $R=1$, as asked in Section 6 of
[Pham, Ta and Vu](https://arxiv.org/pdf/2612.22538). Here $M(n)$ is the shortest
period for windows of length $n$. Only $n ≥ 2$ affects the limsup. -/
@[category research open, question value, AMS 5 94]
theorem binary_deletion_constant :
    ∃ M : ℕ → ℕ,
      (∀ k : ℕ, 0 < k →
        IsLeast {p : ℕ | ∃ w : Fin p → Bool, CoversByDeletion k w} (M (k + 1))) ∧
      Filter.limsup (fun n : ℕ => (n : ℝ) * M n / 2 ^ n) Filter.atTop =
        binary_deletion_constant.answer := by
  sorry

end Arxiv.«2612.22538»
