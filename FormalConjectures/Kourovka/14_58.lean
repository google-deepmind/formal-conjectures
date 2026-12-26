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
# Problem 14.58

by V. D. Mazurov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.58.
-/

@[expose] public section

namespace Kourovka.«14.58»

/--
(a) Suppose that $A$ is a periodic group of regular automorphisms of an abelian group. Is $A$
cyclic if $A$ has prime exponent?

The group $A$ acts faithfully on the abelian group $V$, and the automorphisms are regular: no
non-identity element of $A$ fixes a non-zero element of $V$. Part (b) of the original problem is
solved and is not stated here.
-/
@[category research open, question, AMS 20]
theorem kourovka_14_58 :
    ∀ (A : Type) [Group A] (V : Type) [AddCommGroup V] [DistribMulAction A V],
      FaithfulSMul A V → IsMulTorsion A →
        (∀ (a : A) (v : V), a • v = v → a = 1 ∨ v = 0) →
        (Monoid.exponent A).Prime → IsCyclic A := by
  sorry

/-- Inversion is a regular automorphism of the additive group of integers. -/
@[category test, AMS 20]
theorem neg_int_regular : ∀ v : ℤ, -v = v → v = 0 := by
  intro v h
  omega

end Kourovka.«14.58»
