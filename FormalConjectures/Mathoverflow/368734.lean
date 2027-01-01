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
# Mathoverflow 368734: Nonlinear integer polynomials inducing permutations of order $p$ modulo $p$

For a nonconstant linear polynomial, the translation $x\mapsto x+1$ induces a permutation of
order $p$ on $\mathbb{Z}/p\mathbb{Z}$ for every prime $p$. This file asks whether some integer
polynomial of degree at least $2$ induces a permutation of order $p$ for infinitely many
primes $p$.

*References:*
- [mathoverflow/368734](https://mathoverflow.net/questions/368734).
- Asked by *user158636*.
-/

@[expose] public section

namespace Mathoverflow368734

/-- Is there an integer polynomial $Q$ of degree at least $2$ such that, for infinitely many
primes $p$, the reduction of $Q$ modulo $p$ is a permutation of $\mathbb{Z}/p\mathbb{Z}$ whose
order in the symmetric group is $p$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_368734 :
    ∃ Q : Polynomial ℤ, 2 ≤ Q.natDegree ∧
      {p : ℕ | p.Prime ∧ ∃ σ : Equiv.Perm (ZMod p),
        (∀ x : ZMod p, σ x = (Q.map (Int.castRingHom (ZMod p))).eval x) ∧
        orderOf σ = p}.Infinite := by
  sorry

end Mathoverflow368734
