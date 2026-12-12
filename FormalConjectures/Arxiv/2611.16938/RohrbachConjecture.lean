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
# Rohrbach's conjecture for finite groups

Rohrbach's conjecture asks for an absolute constant `C` such that every finite group `G` has a
subset `A` with `A * A = G` and `|A| ≤ C * √|G|`. The cited paper claims a proof, in the stronger
form where `A` is replaced by `h` sets of sizes `|G| ^ αᵢ` with `∑ αᵢ = 1`, and so for each `h` a
subset `A` with `A ^ h = G` and `|A| ≤ c_h * |G| ^ (1 / h)`. The proof is a recent preprint and has
not been formally checked.

*Reference:* [arxiv/2611.16938](https://arxiv.org/abs/2611.16938)
**Rohrbach's conjecture for finite groups**
by *Yong Yang*
-/

@[expose] public section

namespace Arxiv.«2611.16938»

/-- **Rohrbach's conjecture** for finite groups: there is an absolute constant `C` such that every
finite group has a subset `A` of size at most `C * √|G|` with `A * A = G`. -/
@[category research open, AMS 5 20]
theorem rohrbach_conjecture : ∃ C : ℝ, ∀ (G : Type) [Group G] [Fintype G],
    ∃ A : Finset G, (∀ g : G, ∃ a ∈ A, ∃ b ∈ A, a * b = g) ∧
      (A.card : ℝ) ≤ C * Real.sqrt (Fintype.card G) := by
  sorry

/-- The `h`-fold version of Rohrbach's conjecture: for each `h ≥ 1` there is a constant `c` such
that every finite group `G` has a subset `A` of size at most `c * |G| ^ (1 / h)` such that every
element of `G` is a product of `h` elements of `A`. -/
@[category research open, AMS 5 20]
theorem rohrbach_conjecture_h (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, ∀ (G : Type) [Group G] [Fintype G],
      ∃ A : Finset G, (∀ g : G, ∃ f : Fin h → G, (∀ i, f i ∈ A) ∧ (List.ofFn f).prod = g) ∧
        (A.card : ℝ) ≤ c * (Fintype.card G : ℝ) ^ ((1 : ℝ) / h) := by
  sorry

end Arxiv.«2611.16938»
