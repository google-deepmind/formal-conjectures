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
# Conjecture 20.37

by M. H. Hooshmand

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v50), Problem 20.37.
See also Problem 19.35 in the Archive of solved problems of the notebook.

The notebook records that any minimal counterexample must be a simple group without prime-index
subgroups [BGV20], [Ho21].

- [BGV20] R. R. Bildanov, V. A. Goryachenko and A. V. Vasil'ev, Siberian Electron. Math. Rep.,
  17 (2020), 683–689.
- [Ho21] M. H. Hooshmand, Commun. Algebra, 49, no. 7 (2021), 2927–2933.
-/

@[expose] public section

open scoped Pointwise

namespace Kourovka.«20.37»

/--
Is it true that for every finite group $G$ and every factorization $|G| = ab$ there exist
subsets $A, B \subseteq G$ with $|A| = a$ and $|B| = b$ such that $G = AB$?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_37 :
    ∀ (G : Type) (_ : Group G), Finite G → ∀ a b : ℕ, Nat.card G = a * b →
      ∃ A B : Set G, A.ncard = a ∧ B.ncard = b ∧ A * B = Set.univ := by
  sorry

end Kourovka.«20.37»
