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
# Conjecture 20.53

by A. A. Makhnev

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.53.
-/

@[expose] public section

open SimpleGraph

namespace Kourovka.«20.53»

/--
A nonisotropic unitary graph $\Gamma$ is distance-regular with intersection array
$\{q(q - 1), (q + 1)(q - 2), q + 1; 1, 1, q(q - 2)\}$ for some prime power $q$.

Does there exist a distance-regular graph with such an intersection array if $q$ is not a prime
power?

Here $q \geqslant 2$ is assumed, so that the entries of the array are meaningful.
-/
@[category research open, question, AMS 5 20]
theorem kourovka_20_53 :
    ∃ q : ℕ, 2 ≤ q ∧ ¬ IsPrimePow q ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Γ : SimpleGraph V)
        (_ : DecidableRel Γ.Adj),
        HasIntersectionArray Γ [q * (q - 1), (q + 1) * (q - 2), q + 1] [1, 1, q * (q - 2)] := by
  sorry

end Kourovka.«20.53»
