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
# Problem 12.75

by D. M. Smirnov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 12.75.
-/

@[expose] public section

namespace Kourovka.«12.75»

/-- Terms in the language of lattices, built from variables using binary joins and meets. -/
inductive LatticeTerm where
  | var : ℕ → LatticeTerm
  | sup : LatticeTerm → LatticeTerm → LatticeTerm
  | inf : LatticeTerm → LatticeTerm → LatticeTerm

/-- Evaluation of a lattice term. -/
def LatticeTerm.eval {L : Type*} [Lattice L] (v : ℕ → L) : LatticeTerm → L
  | .var i => v i
  | .sup s t => s.eval v ⊔ t.eval v
  | .inf s t => s.eval v ⊓ t.eval v

/--
Is the class of lattices of normal subgroups of groups a variety of lattices?

The normal subgroups of a group form a sublattice of its subgroup lattice. The class is a variety
if every lattice satisfying all lattice identities common to these normal subgroup lattices is
isomorphic to a sublattice of the lattice of normal subgroups of some group. The lattice
operations are binary joins and meets; the bounds are not included in the signature. The lattice is
assumed nonempty, as is usual for varieties, since otherwise the identity hypothesis would hold
vacuously. Representing the lattice as a sublattice, rather than as the full normal-subgroup
lattice, matters: the chain $\mathbb{N}$ embeds into the normal-subgroup lattice of the direct sum
of countably many copies of $C_2$, but it has no greatest element, while every full
normal-subgroup lattice has one.
-/
@[category research open, question, AMS 6 20]
theorem kourovka_12_75 :
    ∀ (L : Type) [Lattice L] [Nonempty L],
      (∀ s t : LatticeTerm,
        (∀ (G : Type) [Group G], ∀ v : ℕ → Subgroup G, (∀ i, (v i).Normal) →
          s.eval v = t.eval v) →
        ∀ v : ℕ → L, s.eval v = t.eval v) →
      ∃ (G : Type) (_ : Group G) (e : L → Subgroup G),
        Function.Injective e ∧ (∀ x : L, (e x).Normal) ∧
        (∀ x y : L, e (x ⊔ y) = e x ⊔ e y) ∧
        (∀ x y : L, e (x ⊓ y) = e x ⊓ e y) := by
  sorry

/-- Evaluation of lattice terms commutes with lattice homomorphisms. -/
@[category test, AMS 6]
theorem LatticeTerm.eval_map {L M : Type*} [Lattice L] [Lattice M]
    (f : LatticeHom L M) (v : ℕ → L) (t : LatticeTerm) :
    t.eval (fun i => f (v i)) = f (t.eval v) := by
  induction t with
  | var i => rfl
  | sup s t hs ht => simp [LatticeTerm.eval, hs, ht]
  | inf s t hs ht => simp [LatticeTerm.eval, hs, ht]

end Kourovka.«12.75»
