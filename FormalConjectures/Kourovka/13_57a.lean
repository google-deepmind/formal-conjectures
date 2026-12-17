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
# Conjecture 13.57(a)

by E. I. Khukhro

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.57.

- [MN96] V. D. Mazurov and T. L. Nedorezov, *Finite groups admitting an automorphism of prime
  order with central fixed points*, Algebra and Logic, 35, no. 6 (1996), 392–397.
-/

@[expose] public section

namespace Kourovka.«13.57a»

/--
Let $\varphi$ be an automorphism of prime order $p$ of a finite group $G$ such that
$C_{G}(\varphi)\leqslant Z(G)$. a) Is $G$ soluble if $p=3$?

Here $C_G(\varphi)$ is the subgroup of the elements of $G$ fixed by $\varphi$, and $Z(G)$ is the
centre of $G$.

The group $G$ is soluble for $p=2$, and there are examples of unsoluble $G$ for all $p>3$ [MN96].
-/
@[category research open, question, AMS 20]
theorem kourovka_13_57a :
    ∀ (G : Type) (_ : Group G), Finite G →
      ∀ φ : MulAut G, orderOf φ = 3 →
        (∀ g : G, φ g = g → g ∈ Subgroup.center G) → Group.IsSolvable G := by
  sorry

end Kourovka.«13.57a»
