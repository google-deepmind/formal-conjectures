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
# Conjecture 18.117

by P. Shumyatsky

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v51), Problem 18.117.

- [Sh15] P. Shumyatsky, *Commutators of elements of coprime orders in finite groups*,
  Forum Math., 27, no. 1 (2015), 575–583.
- [PS12] M. A. Pellegrini and P. Shumyatsky, *Coprime commutators in $PSL(2,q)$*,
  Arch. Math., 99 (2012), 501–507.
- [LOST10] M. W. Liebeck, E. A. O'Brien, A. Shalev and Pham Huu Tiep, *The Ore conjecture*,
  J. Eur. Math. Soc., 12, no. 4 (2010), 939–1008.
-/

@[expose] public section

open scoped commutatorElement

namespace Kourovka.«18.117»

/--
Is every element of a nonabelian finite simple group a commutator of two elements of coprime
orders?

The answer is known to be "yes" for the alternating groups [Sh15] and for $PSL(2, q)$ [PS12].

The hypothesis `∃ a b : G, a * b ≠ b * a` says that the group is nonabelian. The commutator
`⁅x, y⁆` is `x * y * x⁻¹ * y⁻¹`. Other conventions give the same set of commutators, and
coprimality of orders is symmetric, so the choice does not matter.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_117 :
    ∀ (G : Type) (_ : Group G), Finite G → IsSimpleGroup G → (∃ a b : G, a * b ≠ b * a) →
      ∀ g : G, ∃ x y : G, g = ⁅x, y⁆ ∧ Nat.Coprime (orderOf x) (orderOf y) := by
  sorry

/--
Every element of the alternating group $A_n$ with $n \ge 5$ is a commutator of two elements of
coprime orders [Sh15, Theorem 3.1]. The paper proves more: one element has odd order and the
other has order dividing $4$.
-/
@[category research solved, AMS 20, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000112"]
theorem kourovka_18_117.variants.alternating (n : ℕ) (hn : 5 ≤ n) :
    ∀ g : alternatingGroup (Fin n), ∃ x y : alternatingGroup (Fin n),
      g = ⁅x, y⁆ ∧ Nat.Coprime (orderOf x) (orderOf y) := by
  sorry

/--
Ore's conjecture, proved in [LOST10]: every element of a nonabelian finite simple group is a
commutator. Problem 18.117 adds the condition that the two elements have coprime orders.
-/
@[category research solved, AMS 20]
theorem kourovka_18_117.variants.ore :
    ∀ (G : Type) (_ : Group G), Finite G → IsSimpleGroup G → (∃ a b : G, a * b ≠ b * a) →
      ∀ g : G, ∃ x y : G, g = ⁅x, y⁆ := by
  sorry

end Kourovka.«18.117»
