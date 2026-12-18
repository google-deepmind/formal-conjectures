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
# Conjecture 21.28

by T. C. Burness, M. Fusari

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.28.

- [BF24] T. C. Burness and M. Fusari, *On derangements in simple permutation groups*,
  [arXiv:2409.01043](https://arxiv.org/abs/2409.01043) (2024).
-/

@[expose] public section

namespace Kourovka.«21.28»

/--
Let $G$ be a finite simple transitive permutation group, and let $\delta(G)$ be the proportion
of derangements in $G$. Is it true that $\delta(G)\geqslant 89/325$? Note that
$\delta(G)=89/325$ for the action of the Tits group $G={}^{2}F_{4}(2)^{\prime}$ on the cosets of a
maximal parabolic subgroup of the form $2^{2}.[2^{8}].S_{3}$.

A permutation group on $\Omega$ is a group acting faithfully on $\Omega$, and a derangement is an
element with no fixed points. For a cyclic group of prime order $p$ acting regularly (its only
faithful transitive action), $\delta(G) = (p-1)/p \geqslant 1/2$, so abelian simple groups need
not be excluded.

It is known that $\delta(G) \geqslant 0.016$ for all sufficiently large finite simple transitive
groups, and $\delta(G) \geqslant 89/325$ holds for all finite simple primitive groups with
soluble point stabilisers [BF24].
-/
@[category research open, question, AMS 20]
theorem kourovka_21_28 :
    ∀ (G : Type) (_ : Group G) (Ω : Type) (_ : MulAction G Ω), Finite G → IsSimpleGroup G →
      FaithfulSMul G Ω → MulAction.IsPretransitive G Ω →
        (89 / 325 : ℚ) ≤ (Nat.card {g : G // ∀ ω : Ω, g • ω ≠ ω} : ℚ) / Nat.card G := by
  sorry

end Kourovka.«21.28»
