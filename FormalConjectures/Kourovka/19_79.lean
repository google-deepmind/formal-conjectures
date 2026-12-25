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
# Conjecture 19.79

by J.-P. Serre

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.79.
-/

@[expose] public section

namespace Kourovka.«19.79»

/--
(T. Springer). Let $G$ be a group. Suppose that for every integer $n>0$ the group $G$ has a unique
(up to isomorphism) irreducible complex linear representation of dimension $n$. (Note that
$G=SL(2,{\mathbb{Q}})$ has these properties, by a theorem of Borel–Tits (Ann. Math., 97 (1973),
499–571).) Is it true that $G$ has a normal subgroup $N$ such that $G/N$ is isomorphic to
$SL(2,{\mathbb{Q}})$?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_79 :
    ∀ (G : Type) (_ : Group G),
      (∀ n : ℕ, 0 < n → ∃ ρ : Representation ℂ G (Fin n → ℂ), ρ.IsIrreducible ∧
        ∀ σ : Representation ℂ G (Fin n → ℂ), σ.IsIrreducible →
          ∃ T : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), ∀ g v, T (σ g v) = ρ g (T v)) →
        ∃ (N : Subgroup G) (_ : N.Normal),
          Nonempty (G ⧸ N ≃* Matrix.SpecialLinearGroup (Fin 2) ℚ) := by
  sorry

end Kourovka.«19.79»
