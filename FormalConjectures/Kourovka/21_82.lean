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
# Conjecture 21.82

by A. Lubotzky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.82.

- [CLT26] W. Y. Chen, A. Lubotzky and Pham Huu Tiep, *Finite simple characteristic quotients of
  the free group of rank 2*, Comment. Math. Helv., 101, no. 2 (2026), 305–344,
  [arXiv:2308.14302](https://arxiv.org/abs/2308.14302).

See also Problem 21.81 of the notebook, Wiegold's conjecture. It implies this conjecture, because
for $n \geqslant 3$ a finite simple group is a quotient of $F_n$ by more than one normal subgroup.
-/

@[expose] public section

namespace Kourovka.«21.82»

/--
Conjecture: For $n\geqslant 3$, there are no finite simple characteristic quotients of the free
group $F_{n}$.

A characteristic quotient of $F_n$ is a quotient of $F_n$ by a characteristic subgroup, that is,
a subgroup that every automorphism of $F_n$ maps to itself. The quotients of $F_n$ isomorphic to
a group $\Gamma$ are given by the kernels of the surjective homomorphisms $F_n \to \Gamma$.

The notebook does not say that the simple group is non-abelian, so the statement allows cyclic
groups of prime order. For these groups the conjecture is true by a direct argument.

This is not true for $n=2$ [CLT26].
-/
@[category research open, AMS 20]
theorem kourovka_21_82 :
    ∀ n : ℕ, 3 ≤ n →
      ∀ (Γ : Type) (_ : Group Γ), Finite Γ → IsSimpleGroup Γ →
        ∀ f : FreeGroup (Fin n) →* Γ, Function.Surjective f → ¬ f.ker.Characteristic := by
  sorry

end Kourovka.«21.82»
