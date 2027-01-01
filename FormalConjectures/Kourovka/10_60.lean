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
# Conjecture 10.60

by A. I. Sozutov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 10.60.
-/

@[expose] public section

namespace Kourovka.«10.60»

/--
Does every periodic group ($p$-group) $A$ of regular automorphisms of an abelian group have
non-trivial centre?

Editors' comment (2001): The answer is affirmative if $A$ contains an element of order 2 or 3
(A. Kh. Zhurtov, Siberian Math. J., 41, no. 2 (2000), 268–275).

The group $A$ acts faithfully on the abelian group $V$, and the automorphisms are regular: no
non-identity element of $A$ fixes a non-zero element of $V$. The trivial group has trivial
centre, so $A$ is assumed non-trivial.
-/
@[category research open, question, AMS 20]
theorem kourovka_10_60 :
    ∀ (A : Type) (_ : Group A) (V : Type) (_ : AddCommGroup V) (_ : DistribMulAction A V),
      FaithfulSMul A V → IsMulTorsion A → Nontrivial A →
        (∀ (a : A) (v : V), a • v = v → a = 1 ∨ v = 0) → Subgroup.center A ≠ ⊥ := by
  sorry

/-- The same question for a $p$-group $A$ of regular automorphisms of an abelian group. -/
@[category research open, question, AMS 20]
theorem kourovka_10_60.variants.p_group :
    ∀ (p : ℕ), p.Prime → ∀ (A : Type) (_ : Group A) (V : Type) (_ : AddCommGroup V)
      (_ : DistribMulAction A V), FaithfulSMul A V → IsPGroup p A → Nontrivial A →
        (∀ (a : A) (v : V), a • v = v → a = 1 ∨ v = 0) → Subgroup.center A ≠ ⊥ := by
  sorry

end Kourovka.«10.60»
