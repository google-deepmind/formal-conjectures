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
# Erdős Problem 278: extremal covered densities

*Reference:* [erdosproblems.com/278](https://www.erdosproblems.com/278)

Standalone Lean proof of the minimum-density result:
<https://github.com/AItoBit/erdos278-palomar/blob/64243d09d74a91c470567346fb9f09afe1c8c508/Solution.lean>.
-/

@[expose] public section

namespace CongruenceCovering

open Filter Topology

variable {ι : Type*} [Fintype ι]

/-- `x` is covered by the system of congruences `x ≡ a i (mod n i)`. -/
def Covered (n : ι → ℕ) (a : ι → ℤ) (x : ℤ) : Prop := ∃ i, x ≡ a i [ZMOD n i]

open Classical in
/-- A set `s ⊆ ℕ` has natural density `δ`. -/
def HasNatDensity (s : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (((Finset.range N).filter (· ∈ s)).card : ℝ) / N) atTop (𝓝 δ)

end CongruenceCovering

namespace Erdos278

open CongruenceCovering

def erdos_278.parts.i.answer (A : Finset ℕ) : ℝ := sorry

/--
Let $A=\{n_1<\cdots<n_r\}$ be a finite set of positive integers. What is the maximum
density of integers covered by a suitable choice of congruences $a_i\pmod{n_i}$?
-/
@[category research open, question value, AMS 11]
theorem erdos_278.parts.i (A : Finset ℕ) (hA : ∀ n ∈ A, 0 < n) :
    IsGreatest {δ : ℝ | ∃ a : ↥A → ℤ,
      HasNatDensity {x : ℕ | Covered (fun n : ↥A => n.val) a x} δ}
      (erdos_278.parts.i.answer A) := by
  sorry

variable {ι : Type*} [Fintype ι]

/-- The natural density of a finite union of residue classes is minimized when all residues
are equal. Its minimum is the inclusion–exclusion sum of the reciprocals of the least common
multiples. This is the second question of Erdős Problem 278, settled by Rogers and Simpson. -/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000288"]
theorem erdos_278_min (n : ι → ℕ) (hn : ∀ i, 0 < n i) :
    ∃ δ : (ι → ℤ) → ℝ,
      (∀ a, HasNatDensity {x : ℕ | Covered n a x} (δ a)) ∧
      (∀ a, δ 0 ≤ δ a) ∧
      (∀ c : ℤ, δ (fun _ => c) = δ 0) ∧
      δ 0 = ∑ t ∈ (Finset.univ : Finset ι).powerset.filter (·.Nonempty),
        (-1 : ℝ) ^ (t.card + 1) / ((t.lcm n : ℕ) : ℝ) := by
  sorry

end Erdos278
