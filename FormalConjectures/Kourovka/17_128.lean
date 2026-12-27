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
          Function.Injective φ →
          (∀ x : T ⋊[φ] A, SemidirectProduct.rightHom x ≠ 1 → orderOf x = p) →
            ∀ t : T, t ^ p = 1 := by
  sorry

end Kourovka.«17.128»
