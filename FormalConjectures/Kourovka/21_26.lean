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
# Conjecture 21.26

by T. C. Burness

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.26.

- [LS26] F. Lisi and L. Sabatini, *Sylow subgroups for distinct primes and intersection of
  nilpotent subgroups*, J. Algebra, 693 (2026), 824–837,
  [arXiv:2505.21222](https://arxiv.org/abs/2505.21222).
- [BH25] T. C. Burness and H. Y. Huang, *On the intersections of nilpotent subgroups in simple
  groups*, [arXiv:2508.03479](https://arxiv.org/abs/2508.03479).
- [HLRS26] H. Y. Huang, F. Lisi, A. Rizzoli and L. Sabatini, *Sylow synchronization in finite
  groups: the good case*, [arXiv:2609.28403](https://arxiv.org/abs/2609.28403).
-/

@[expose] public section

namespace Kourovka.«21.26»

/--
(F. Lisi, L. Sabatini). Let $G$ be a non-trivial finite group and let $p_{1},\ldots,p_{k}$ be the
distinct prime divisors of $|G|$. For each $i$, let $H_{i}$ be a Sylow $p_{i}$-subgroup of $G$.
Is it true that there exists an element $x\in G$ such that for all $i$ the subgroup
$H_{i}\cap H_{i}^{x}$ is inclusion-minimal in $\{H_{i}\cap H_{i}^{g}\,:\,g\in G\}$?

The statement writes the conjugate of $H_i$ by $g$ as the image of $H_i$ under the inner
automorphism $h \mapsto g h g^{-1}$. The other convention $g^{-1} H_i g$ gives the same family of
subgroups and an equivalent statement, with $x^{-1}$ in place of $x$.

This is a conjecture of [LS26]. It holds for all finite simple groups [BH25], [HLRS26].
-/
@[category research open, question, AMS 20]
theorem kourovka_21_26 :
    ∀ (G : Type) (_ : Group G), Finite G → Nontrivial G →
      ∀ H : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
        ∃ x : G, ∀ p : (Nat.card G).primeFactors,
          Minimal
            (· ∈ Set.range fun g : G ↦
              (H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj g).toMonoidHom)
            ((H p : Subgroup G) ⊓ (H p : Subgroup G).map (MulAut.conj x).toMonoidHom) := by
  sorry

end Kourovka.«21.26»
