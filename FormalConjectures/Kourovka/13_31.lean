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
# Problem 13.31

by P. J. Cameron

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.31.
- C. del Valle and C. M. Roney-Dougal, *On Cameron's Greedy Conjecture*,
  [arXiv:2503.23964](https://arxiv.org/abs/2503.23964).
-/

@[expose] public section

namespace Kourovka.«13.31»

/-- A sequence of points is a *base* for the permutation group $G$ if its pointwise stabilizer
in $G$ is trivial. -/
def IsBase {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) (s : List Ω) : Prop :=
  fixingSubgroup G {x | x ∈ s} = ⊥

/-- A sequence is produced by the *greedy algorithm* if it is a base, none of its proper prefixes
is a base, and each point lies in an orbit of maximum size under the pointwise stabilizer of its
predecessors. -/
def IsGreedyBase {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) (s : List Ω) : Prop :=
  IsBase G s ∧
    ∀ i : Fin s.length,
      ¬ IsBase G (s.take i.val) ∧
      ∀ y : Ω,
        (MulAction.orbit (fixingSubgroup G {x | x ∈ s.take i.val}) y).ncard ≤
        (MulAction.orbit (fixingSubgroup G {x | x ∈ s.take i.val}) s[i]).ncard

/--
Is there a universal constant $c$ such that, for every finite primitive permutation group, every
base produced by the greedy algorithm has size at most $c$ times the minimal base size?

The inequality is stated for every base $t$, which is equivalent to stating it for a base of
minimal size. The constant may be taken to be a natural number.

The answer is negative. Nilradical's [counterexample and recorded
verification](https://nilradical.ai/results/kourovka-13-31/) gives, for any proposed constant $c$, a
finite primitive permutation group with a three-point base and a completed greedy run of length at
least $3c+1$. The statement is recorded here in negated form.
-/
@[category research solved, question, AMS 20]
theorem kourovka_13_31 :
    ¬ (∃ c : ℕ, ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (G : Subgroup (Equiv.Perm Ω)),
        MulAction.IsPreprimitive G Ω →
        ∀ s t : List Ω, IsGreedyBase G s → IsBase G t → s.length ≤ c * t.length ) := by
  sorry

/-- The empty sequence is a greedy base for the trivial permutation group. -/
@[category test, AMS 20]
theorem isGreedyBase_nil_bot (Ω : Type*) :
    IsGreedyBase (⊥ : Subgroup (Equiv.Perm Ω)) [] := by
  constructor
  · unfold IsBase
    exact Subsingleton.elim _ _
  · intro i
    exact Fin.elim0 i

end Kourovka.«13.31»
