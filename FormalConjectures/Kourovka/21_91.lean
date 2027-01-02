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
# Conjecture 21.91

by W. Willems; communicated by G. Malle

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.91.

- [Ma21] G. Malle, *On Willems' conjecture on Brauer character degrees*, Adv. Math., 380 (2021),
  Paper no. 107609.
-/

@[expose] public section

open CategoryTheory

namespace Kourovka.«21.91»

/--
The degree of an irreducible $p$-Brauer character is the dimension of the corresponding simple
module over an algebraically closed field of characteristic $p$. The sum of squares of these
degrees is therefore recorded by a complete set $V_1, \ldots, V_n$ of representatives of the
isomorphism classes of simple modules over $k[G]$, where $k$ is an algebraic closure of
$\mathbb{F}_p$: the modules are simple, pairwise non-isomorphic, and every simple module is
isomorphic to one of them.
-/
def IsCompleteIrreducibleSet (p : ℕ) [Fact p.Prime] (G : Type) [Group G] {n : ℕ}
    (V : Fin n → ModuleCat (MonoidAlgebra (AlgebraicClosure (ZMod p)) G)) : Prop :=
  (∀ i, Simple (V i)) ∧
    (Pairwise fun i j => IsEmpty (V i ≅ V j)) ∧
      ∀ W : ModuleCat (MonoidAlgebra (AlgebraicClosure (ZMod p)) G), Simple W →
        ∃ i, Nonempty (W ≅ V i)

/--
(W. Willems). Conjecture: The sum of squares of the degrees of the irreducible $p$-Brauer
characters of a finite group $G$ is at least the $p'$-part of $|G|$.

This is known to be true for $p = 2$ [Ma21].
-/
@[category research open, AMS 20]
theorem kourovka_21_91 :
    ∀ (p : ℕ) (_ : Fact p.Prime) (G : Type) (_ : Group G), Finite G →
      ∀ (n : ℕ) (V : Fin n → ModuleCat (MonoidAlgebra (AlgebraicClosure (ZMod p)) G)),
        IsCompleteIrreducibleSet p G V →
          ordCompl[p] (Nat.card G) ≤
            ∑ i, Module.finrank (AlgebraicClosure (ZMod p))
              ((ModuleCat.restrictScalars
                (algebraMap (AlgebraicClosure (ZMod p))
                  (MonoidAlgebra (AlgebraicClosure (ZMod p)) G))).obj (V i)) ^ 2 := by
  sorry

/-- The $p'$-part of $p^k$ is $1$. -/
@[category test, AMS 20]
theorem ordCompl_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : ordCompl[p] (p ^ k) = 1 :=
  Nat.ordCompl_self_pow (k := k) hp

end Kourovka.«21.91»
