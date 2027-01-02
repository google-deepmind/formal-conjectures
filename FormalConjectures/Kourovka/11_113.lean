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
# Problem 11.113

by E. I. Khukhro

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.113.
-/

@[expose] public section

namespace Kourovka.«11.113»

/--
(B. Hartley). Is it true that the derived length of a nilpotent periodic group admitting a
regular automorphism of prime-power order $p^n$ is bounded by a function of $p$ and $n$?

An automorphism is regular if it fixes only the identity element.
-/
@[category research open, question, AMS 20]
theorem kourovka_11_113 :
    ∃ f : ℕ → ℕ → ℕ, ∀ p : ℕ, p.Prime → ∀ n : ℕ,
      ∀ (G : Type) [Group G], Group.IsNilpotent G → IsMulTorsion G →
        ∀ φ : MulAut G, orderOf φ = p ^ n → (∀ g : G, φ g = g → g = 1) →
          Subgroup.derivedSeries G (f p n) = ⊥ := by
  sorry

/-- Every abelian group has derived series equal to the trivial subgroup from the first term
onwards. -/
@[category test, AMS 20]
theorem Subgroup.derivedSeries_one_of_commGroup (G : Type*) [CommGroup G] :
    Subgroup.derivedSeries G 1 = ⊥ := by
  rw [Subgroup.derivedSeries_one, commutator_eq_bot]

end Kourovka.«11.113»
