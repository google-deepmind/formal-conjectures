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
# Equational Theories: Equations 20911 and 25087

`Equation20911` ($x = (y \diamond y) \diamond (((z \diamond x) \diamond x) \diamond z)$) and
its dual `Equation25087` ($x = (y \diamond (x \diamond (x \diamond y))) \diamond (z \diamond z)$)
are dual order-$5$ laws in the Equational Theories Project. Nontrivial infinite models are known for
both laws, while it remains open whether either admits a nontrivial finite model (equivalently,
whether every finite model satisfies the singleton law `Equation2`). Exhaustive searches combined
with a Lean-verified normal-form reduction have excluded all nontrivial finite models of order
$n \le 20$.

*References:*
- [Equational Theories blueprint: Order 5 Austin laws](https://teorth.github.io/equational_theories/blueprint/order-5-austin-laws.html)
- [Equational Theories project site (Equation 20911)](https://teorth.github.io/equational_theories/implications/?20911&finite)
- [Equational Theories project site (Equation 25087)](https://teorth.github.io/equational_theories/implications/?25087&finite)
- [Equational Theories issue #1549](https://github.com/teorth/equational_theories/issues/1549)
-/

@[expose] public section

namespace EquationalTheories_20911_25087

class Magma (α : Type) where
  op : α → α → α

local infix:65 " ◇ " => Magma.op

/-- The singleton (triviality) law $x = y$. -/
abbrev Equation2 (G : Type) [Magma G] := ∀ x y : G, x = y

/-- Equation 20911 of the Equational Theories Project. -/
abbrev Equation20911 (G : Type) [Magma G] :=
  ∀ x y z : G, x = (y ◇ y) ◇ (((z ◇ x) ◇ x) ◇ z)

/-- Equation 25087 of the Equational Theories Project (the dual of `Equation20911`). -/
abbrev Equation25087 (G : Type) [Magma G] :=
  ∀ x y z : G, x = (y ◇ (x ◇ (x ◇ y))) ◇ (z ◇ z)

/-- `Equation20911` and `Equation25087` are duals of each other under reversing the magma
operation. -/
@[category test, AMS 8]
theorem Equation20911_iff_dual_Equation25087 (G : Type) [M : Magma G] :
    Equation20911 G ↔ @Equation25087 G ⟨fun x y => M.op y x⟩ := by
  constructor <;> intro h x y z <;> exact h x z y

/-- Does every finite magma satisfying `Equation20911` have at most one element (i.e., does
`Equation20911` admit no nontrivial finite model)? -/
@[category research open, question, AMS 8]
theorem Finite.Equation20911_implies_Equation2 :
    ∀ (G : Type) (_ : Magma G), Finite G → Equation20911 G → Equation2 G := by
  sorry

/-- Does every finite magma satisfying `Equation25087` have at most one element (i.e., does
`Equation25087` admit no nontrivial finite model)? -/
@[category research open, question, AMS 8]
theorem Finite.Equation25087_implies_Equation2 :
    ∀ (G : Type) (_ : Magma G), Finite G → Equation25087 G → Equation2 G := by
  sorry

end EquationalTheories_20911_25087
