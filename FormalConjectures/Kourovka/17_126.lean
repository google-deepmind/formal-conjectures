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
# Problem 17.126

by P. Shumyatsky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.126.
-/

@[expose] public section

namespace Kourovka.«17.126»

open scoped commutatorElement

/--
Suppose that $G$ is a residually finite group satisfying the identity $[x, y]^n = 1$. Must
$[G, G]$ be locally finite?

An equivalent question: let $G$ be a finite soluble group satisfying the identity
$[x, y]^n = 1$; is the Fitting height of $G$ bounded in terms of $n$? Cf. Archive, 13.34.

A group is locally finite if every finitely generated subgroup is finite. Here $n \ge 1$, since
the identity is empty for $n = 0$. Mathlib's commutator `⁅x, y⁆` is $xyx^{-1}y^{-1}$; the
identity is the same for either convention.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_126 :
    ∀ n : ℕ, 0 < n → ∀ (G : Type) (_ : Group G), Group.ResiduallyFinite G →
      (∀ x y : G, ⁅x, y⁆ ^ n = 1) →
        ∀ s : Finset G, (s : Set G) ⊆ commutator G → Finite (Subgroup.closure (s : Set G)) := by
  sorry

end Kourovka.«17.126»
