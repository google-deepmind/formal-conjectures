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
# Conjecture 6.21

by V. D. Mazurov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 6.21.
-/

@[expose] public section

namespace Kourovka.«6.21»

/--
G. Higman proved that, for any prime number $p$, there exists a natural number $\chi(p)$ such that
the nilpotency class of any finite group $G$ having an automorphism of order $p$ without
non-trivial fixed points does not exceed $\chi(p)$. At the same time he showed that
$\chi(p)\geqslant(p^{2}-1)/4$ for any such Higman's function $\chi$. Find the best possible
Higman's function. Is it the function defined by equalities $\chi(p)=(p^{2}-1)/4$ for $p>2$ and
$\chi(2)=1$? This is known to be true for $p\leqslant 7$.

By Higman's lower bound, the question is whether the class is at most $(p^2-1)/4$ for every prime
$p>2$; the case $p=2$ (the group is abelian) is classical. Class at most $c$ means
`(⊤ : Subgroup G).lowerCentralSeries c = ⊥`.
-/
@[category research open, question, AMS 20]
theorem kourovka_6_21 :
    ∀ p : ℕ, p.Prime → 2 < p → ∀ (G : Type) (_ : Group G), Finite G → ∀ φ : MulAut G,
      orderOf φ = p → (∀ g : G, φ g = g → g = 1) →
        (⊤ : Subgroup G).lowerCentralSeries ((p ^ 2 - 1) / 4) = ⊥ := by
  sorry

end Kourovka.«6.21»
