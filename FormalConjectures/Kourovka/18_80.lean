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
# Conjecture 18.80

by D. S. Passman

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.80.
-/

@[expose] public section

namespace Kourovka.«18.80»

/--
(I. Kaplansky). For $G\neq 1$, show that the augmentation ideal of the group algebra $K[G]$ is equal
to the Jacobson radical of the ring if and only if ${\rm char}\,K=p>0$ and $G$ is a locally finite
$p$-group.

The augmentation ideal is the kernel of the $K$-algebra homomorphism $K[G]\to K$ that maps every
element of $G$ to $1$.
-/
@[category research open, AMS 16 20]
theorem kourovka_18_80 :
    ∀ (K : Type) (_ : Field K) (G : Type) (_ : Group G), Nontrivial G →
      (RingHom.ker (MonoidAlgebra.lift K K G 1) = Ring.jacobson (MonoidAlgebra K G) ↔
        ∃ p : ℕ, p.Prime ∧ CharP K p ∧ IsPGroup p G ∧ ∀ H : Subgroup G, H.FG → Finite H) := by
  sorry

end Kourovka.«18.80»
