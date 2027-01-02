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
# Problem 21.22

by H. Bradford and F. Fournier-Facio

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.22.

- [BFF24] H. Bradford and F. Fournier-Facio, *Hopfian wreath products and the stable finiteness
  conjecture*, Math. Z. 308 (2024), Paper no. 58.
-/

@[expose] public section

namespace Kourovka.«21.22»

/--
The *restricted wreath product* $G \wr H$: the semidirect product of the group of finitely
supported functions $H \to G$ (with pointwise multiplication) by $H$, where $H$ acts by
$(h \cdot f)(x) = f(h^{-1} x)$.
-/
@[ext]
structure RestrictedWreathProduct (G H : Type*) [Group G] [Group H] where
  /-- The finitely supported function $H \to G$. -/
  left : {f : H → G // {x | f x ≠ 1}.Finite}
  /-- The element of $H$. -/
  right : H

namespace RestrictedWreathProduct

variable {G H : Type*} [Group G] [Group H]

instance : One (RestrictedWreathProduct G H) :=
  ⟨⟨⟨fun _ => 1, by simp⟩, 1⟩⟩

instance : Mul (RestrictedWreathProduct G H) :=
  ⟨fun a b => ⟨⟨fun x => a.left.1 x * b.left.1 (a.right⁻¹ * x), by
    refine (a.left.2.union (b.left.2.image (fun y => a.right * y))).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    by_cases ha : a.left.1 x = 1
    · right
      refine ⟨a.right⁻¹ * x, ?_, by simp⟩
      simp only [Set.mem_ofPred_eq]
      intro hb
      exact hx (by rw [ha, hb, one_mul])
    · left
      exact ha⟩, a.right * b.right⟩⟩

instance : Inv (RestrictedWreathProduct G H) :=
  ⟨fun a => ⟨⟨fun x => (a.left.1 (a.right * x))⁻¹, by
    refine (a.left.2.image (fun y => a.right⁻¹ * y)).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    refine ⟨a.right * x, ?_, by simp⟩
    simp only [Set.mem_ofPred_eq]
    intro h
    exact hx (by rw [h, inv_one])⟩, a.right⁻¹⟩⟩

@[category API, AMS 20, simp] theorem one_left_apply (x : H) :
    ((1 : RestrictedWreathProduct G H).left.1 x) = 1 := rfl

@[category API, AMS 20, simp] theorem one_right : (1 : RestrictedWreathProduct G H).right = 1 := rfl

@[category API, AMS 20, simp] theorem mul_left_apply (a b : RestrictedWreathProduct G H) (x : H) :
    ((a * b).left.1 x) = a.left.1 x * b.left.1 (a.right⁻¹ * x) := rfl

@[category API, AMS 20, simp] theorem mul_right (a b : RestrictedWreathProduct G H) :
    (a * b).right = a.right * b.right := rfl

@[category API, AMS 20, simp] theorem inv_left_apply (a : RestrictedWreathProduct G H) (x : H) :
    (a⁻¹.left.1 x) = (a.left.1 (a.right * x))⁻¹ := rfl

@[category API, AMS 20, simp] theorem inv_right (a : RestrictedWreathProduct G H) : a⁻¹.right = a.right⁻¹ := rfl

instance : Group (RestrictedWreathProduct G H) where
  mul_assoc a b c := by
    ext x
    · simp only [mul_left_apply]
      rw [mul_assoc]
      simp only [mul_right, mul_inv_rev, mul_assoc]
    · simp [mul_assoc]
  one_mul a := by
    ext x
    · simp
    · simp
  mul_one a := by
    ext x
    · simp
    · simp
  inv_mul_cancel a := by
    ext x
    · simp
    · simp

end RestrictedWreathProduct

/-- A group is *Hopfian* if every surjective endomorphism of it is injective. -/
def IsHopfian (G : Type*) [Group G] : Prop :=
  ∀ f : G →* G, Function.Surjective f → Function.Injective f

/--
(H. Bradford, F. Fournier-Facio). Is the restricted wreath product $G \wr H$ of two finitely
generated Hopfian groups $G$ and $H$ Hopfian?

The answer is negative. [Bradford–Fournier-Facio, Theorem
4.11](https://arxiv.org/pdf/2211.01510#page=22) shows that the abelian-base case is equivalent to
Kaplansky's direct-finiteness conjecture, and the characteristic-two case of the [Mghirbi–Douglas
Main Theorem](https://arxiv.org/abs/2611.04599) refutes that conjecture. Since finitely generated
abelian groups are Hopfian, this refutes the universal statement, which is recorded here in negated
form.
-/
@[category research solved, question, AMS 20]
theorem kourovka_21_22 :
    ¬ (∀ (G H : Type) (_ : Group G) (_ : Group H), Group.FG G → Group.FG H →
        IsHopfian G → IsHopfian H → IsHopfian (RestrictedWreathProduct G H)) := by
  sorry

/-- The trivial group is Hopfian. -/
@[category test, AMS 20]
theorem isHopfian_of_subsingleton (G : Type*) [Group G] [Subsingleton G] : IsHopfian G :=
  fun _ _ _ _ _ => Subsingleton.elim _ _

/-- Every finite group is Hopfian. -/
@[category test, AMS 20]
theorem isHopfian_of_finite (G : Type*) [Group G] [Finite G] : IsHopfian G :=
  fun _ hf => (Finite.injective_iff_surjective).2 hf

/-- The restricted wreath product of two trivial groups is trivial. -/
@[category test, AMS 20]
theorem restrictedWreathProduct_subsingleton (G H : Type*) [Group G] [Group H]
    [Subsingleton G] [Subsingleton H] : Subsingleton (RestrictedWreathProduct G H) :=
  ⟨fun a b => by
    ext x
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _⟩

end Kourovka.«21.22»
