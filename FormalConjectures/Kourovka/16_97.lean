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
# Problem 16.97

by G. Traustason

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.97.
-/

@[expose] public section

namespace Kourovka.«16.97»

/-- A subgroup `H` of `G` is subnormal of defect at most `n` if there is a chain
`H = H₀ ≤ H₁ ≤ ⋯ ≤ Hₙ = G` of subgroups with each `Hᵢ` normal in `Hᵢ₊₁`. -/
def IsSubnormalOfDefectLE {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) : Prop :=
  ∃ c : ℕ → Subgroup G, c 0 = H ∧ c n = ⊤ ∧ ∀ i < n, c i ≤ c (i + 1) ∧
    ((c i).subgroupOf (c (i + 1))).Normal

@[category test, AMS 20]
theorem isSubnormalOfDefectLE_top {G : Type*} [Group G] :
    IsSubnormalOfDefectLE (⊤ : Subgroup G) 0 :=
  ⟨fun _ ↦ ⊤, rfl, rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/--
Let $G$ be a torsion-free group with all subgroups subnormal of defect at most $n$. Must $G$
then be nilpotent of class at most $n$? (This is known to be true for $n < 5$.)

Subnormal of defect at most $n$ is formalised by `IsSubnormalOfDefectLE`. The statement is for
every natural number $n$, including $n = 0$, where $G$ is trivial and has class $0$.
-/
@[category research open, question, AMS 20]
theorem kourovka_16_97 :
    ∀ (n : ℕ) (G : Type) (_ : Group G), Monoid.IsTorsionFree G →
      (∀ H : Subgroup G, IsSubnormalOfDefectLE H n) →
        Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ n := by
  sorry

end Kourovka.«16.97»
