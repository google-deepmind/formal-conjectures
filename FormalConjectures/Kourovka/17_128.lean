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
# Problem 17.128

by E. Jabara

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.128.
-/

@[expose] public section

namespace Kourovka.«17.128»

/--
Let $T$ be a finite $p$-group admitting an elementary abelian group of automorphisms $A$ of
order $p^2$ such that in the semidirect product $P = T \rtimes A$ every element of
$P \setminus T$ has order $p$. Does it follow that $T$ is of exponent $p$?

Here $A$ is elementary abelian of order $p^2$ when $|A| = p^2$ and $a^p = 1$ for all $a \in A$
(groups of order $p^2$ are abelian), and $T$ is identified with its image in $P = T \rtimes A$,
so $P \setminus T$ consists of the elements whose component in $A$ is nontrivial.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_128 :
    ∀ (p : ℕ) (_ : p.Prime) (T A : Type) (_ : Group T) (_ : Group A) (_ : Finite T),
      IsPGroup p T → Nat.card A = p ^ 2 → (∀ a : A, a ^ p = 1) →
        ∀ φ : A →* MulAut T,
          (∀ x : T ⋊[φ] A, SemidirectProduct.rightHom x ≠ 1 → orderOf x = p) →
            ∀ t : T, t ^ p = 1 := by
  sorry

/-- The Klein four-group $C_2 \times C_2$, written multiplicatively. -/
abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

@[category API, AMS 20]
theorem V4_pow_two : ∀ g : V4, g ^ 2 = 1 := by decide

/-- The semidirect product of $C_2 \times C_2$ with itself under the trivial action has
exponent dividing $2$. -/
@[category API, AMS 20]
theorem semidirect_pow_two (x : V4 ⋊[(1 : V4 →* MulAut V4)] V4) : x ^ 2 = 1 := by
  have hl : (x ^ 2).left = 1 := by
    rw [pow_two, SemidirectProduct.mul_left]
    simp only [MonoidHom.one_apply, MulAut.one_apply]
    rw [← sq]
    exact V4_pow_two _
  have hr : (x ^ 2).right = 1 := by
    rw [pow_two, SemidirectProduct.mul_right, ← sq]
    exact V4_pow_two _
  exact SemidirectProduct.ext hl hr

/--
Sanity check: for $p = 2$, the group $T = C_2 \times C_2$ with $A = C_2 \times C_2$ acting
trivially on $T$ satisfies all the hypotheses of Problem 17.128, and $T$ has exponent $2$.
-/
@[category test, AMS 20]
theorem trivial_action_klein :
    IsPGroup 2 V4 ∧ Nat.card V4 = 2 ^ 2 ∧ (∀ a : V4, a ^ 2 = 1) ∧
      (∀ x : V4 ⋊[(1 : V4 →* MulAut V4)] V4,
        SemidirectProduct.rightHom x ≠ 1 → orderOf x = 2) ∧
        ∀ t : V4, t ^ 2 = 1 := by
  refine ⟨fun g ↦ ⟨1, by rw [pow_one]; decide +revert⟩, ?_, V4_pow_two, ?_, V4_pow_two⟩
  · simp [V4, Nat.card_eq_fintype_card]
  · intro x hx
    have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (semidirect_pow_two x)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · exfalso
      apply hx
      rw [orderOf_eq_one_iff.mp h]
      exact map_one _
    · exact h

end Kourovka.«17.128»
