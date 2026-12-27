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
# Conjecture 21.27

by T. C. Burness

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.27.

- [LST20] M. Larsen, A. Shalev and P. H. Tiep, *Products of normal subsets and derangements*,
  [arXiv:2003.12882](https://arxiv.org/abs/2003.12882) (2020).
- [BF24] T. C. Burness and M. Fusari, *On derangements in simple permutation groups*,
  [arXiv:2409.01043](https://arxiv.org/abs/2409.01043) (2024).
-/

@[expose] public section

namespace Kourovka.«21.27»

/--
(M. Larsen, A. Shalev, P. H. Tiep). A permutation on a set $\Omega$ is called a derangement if it
has no fixed points in $\Omega$. Let $G$ be a finite simple transitive permutation group. Is it
true that every element in $G$ is the product of two derangements?

A permutation group on $\Omega$ is a group acting faithfully on $\Omega$. Here "simple" means
non-abelian simple, as in [LST20]: the hypothesis `∃ x y : G, x * y ≠ y * x` excludes the
cyclic groups of prime order. (The cyclic group of order $2$ acting regularly on two points is a
trivial exception: its only derangement squares to the identity.)

The answer is "yes" for all sufficiently large finite simple transitive groups, as explained in
[BF24] using results of [LST20], and for all finite simple primitive groups with soluble point
stabilisers [BF24].
-/
@[category research open, question, AMS 20]
theorem kourovka_21_27 :
    ∀ (G : Type) (_ : Group G) (Ω : Type) (_ : MulAction G Ω), Finite G → IsSimpleGroup G →
      (∃ x y : G, x * y ≠ y * x) → FaithfulSMul G Ω → MulAction.IsPretransitive G Ω →
        ∀ g : G, ∃ a b : G, (∀ ω : Ω, a • ω ≠ ω) ∧ (∀ ω : Ω, b • ω ≠ ω) ∧ g = a * b := by
  sorry

end Kourovka.«21.27»
