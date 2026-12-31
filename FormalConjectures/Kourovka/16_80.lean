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
# Problem 16.80

by N. S. Romanovskii

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.80.
-/

@[expose] public section

namespace Kourovka.«16.80»

/-- The quotient of the free product of the groups $A_i$ obtained by imposing the relations
$r_j = 1$. -/
abbrev QuotientByRelations {n m : ℕ} (A : Fin n → Type) [∀ i, Group (A i)]
    (r : Fin m → Monoid.CoprodI A) : Type :=
  Monoid.CoprodI A ⧸ Subgroup.normalClosure (Set.range r)

/--
Suppose that a group $G$ is obtained from the free product of torsion-free groups
$A_1, \ldots, A_n$ by imposing $m$ additional relations, where $m < n$. Is it true that the free
product of some $n - m$ of the $A_i$ embeds into $G$?

The Kourovka Notebook leaves the embedding map unspecified. This formalization uses the
arbitrary-embedding reading: it asks whether there exists any injective homomorphism from the free
product of the selected torsion-free groups into $G$, without requiring that this homomorphism be
induced by the quotient map.
-/
@[category research open, question, AMS 20]
theorem kourovka_16_80 :
    ∀ (n m : ℕ) (A : Fin n → Type) (_ : ∀ i, Group (A i)),
      m < n → (∀ i, IsMulTorsionFree (A i)) →
      ∀ r : Fin m → Monoid.CoprodI A,
        ∃ S : Finset (Fin n), S.card = n - m ∧
          ∃ f : Monoid.CoprodI (fun i : S => A i) →* QuotientByRelations A r,
            Function.Injective f := by
  sorry

/-- Each factor of a free product embeds into the free product. -/
@[category test, AMS 20]
theorem factor_embeds {n : ℕ} (A : Fin n → Type) [∀ i, Group (A i)] (i : Fin n) :
    Function.Injective (Monoid.CoprodI.of : A i →* Monoid.CoprodI A) :=
  Monoid.CoprodI.of_injective i

end Kourovka.«16.80»
