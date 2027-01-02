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
# Problem 10.53

by S. V. Rychkov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 10.53.
-/

@[expose] public section

namespace Kourovka.«10.53»

/-- The *Reid class*: the smallest class of abelian groups containing $\mathbb{Z}$ and closed
under direct sums, direct products, and isomorphism. Groups and index sets are taken in
$\mathrm{Type}$. -/
inductive ReidClass : (A : Type) → [AddCommGroup A] → Prop
  | int : ReidClass ℤ
  | sum (I : Type) (A : I → Type) [∀ i, AddCommGroup (A i)] :
      (∀ i, ReidClass (A i)) → ReidClass (DirectSum I A)
  | prod (I : Type) (A : I → Type) [∀ i, AddCommGroup (A i)] :
      (∀ i, ReidClass (A i)) → ReidClass ((i : I) → A i)
  | iso {A B : Type} [AddCommGroup A] [AddCommGroup B] :
      ReidClass A → (A ≃+ B) → ReidClass B

/--
(M. Dugas). Let $\mathcal{R}$ be the Reid class, the smallest class of abelian groups containing
$\mathbb{Z}$ and closed under direct sums and direct products. Is $\mathcal{R}$ closed under
taking direct summands?
-/
@[category research open, question, AMS 20]
theorem kourovka_10_53 :
    ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C],
      ReidClass A → (A ≃+ B × C) → ReidClass B := by
  sorry

/-- The group $\mathbb{Z} \times \mathbb{Z}$ belongs to the Reid class. -/
@[category test, AMS 20]
theorem reidClass_int_prod : ReidClass (ℤ × ℤ) := by
  exact ReidClass.iso (ReidClass.prod Bool (fun _ => ℤ) (fun _ => ReidClass.int))
    { toFun := fun f => (f true, f false)
      invFun := fun p b => if b then p.1 else p.2
      left_inv := by intro f; funext b; cases b <;> rfl
      right_inv := by intro p; rfl
      map_add' := by intro f g; rfl }

end Kourovka.«10.53»
