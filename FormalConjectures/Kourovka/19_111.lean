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
# Problem 19.111

by P. Zusmanovich

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.111.
-/

@[expose] public section

namespace Kourovka.«19.111»

/-- A word $w$ in the free group on countably many generators is a *group identity* (law) of $G$
if $w$ evaluates to $1$ under every assignment of group elements to the generators. -/
def IsGroupIdentity {G : Type} [Group G] (w : FreeGroup ℕ) : Prop :=
  ∀ f : ℕ → G, FreeGroup.lift f w = 1

/-- A word $w$ is a *consequence* of the identity $x^p = 1$ if $w$ is an identity of every group
of exponent dividing $p$. -/
def IsConsequenceOfExponent (p : ℕ) (w : FreeGroup ℕ) : Prop :=
  ∀ (H : Type) [Group H], (∀ h : H, h ^ p = 1) → IsGroupIdentity (G := H) w

/--
Do there exist infinite groups all of whose proper subgroups are cyclic of order $p$ that do not
satisfy any nontrivial group identity except $x^p = 1$ and its consequences?

Note that there exist infinite groups all of whose proper subgroups are infinite cyclic that do
not satisfy any nontrivial group identity (due to A. Olshanskii).

Here $p$ is taken to be a prime, as is standard for groups all of whose proper subgroups have
order $p$, and "proper subgroups" is read as the proper nontrivial subgroups, since the trivial
subgroup is cyclic of order $1$.
-/
@[category research open, question, AMS 20]
theorem kourovka_19_111 :
    ∃ p : ℕ, p.Prime ∧
      ∃ (G : Type) (_ : Group G), Infinite G ∧
        (∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → IsCyclic H ∧ Nat.card H = p) ∧
        ∀ w : FreeGroup ℕ, w ≠ 1 → IsGroupIdentity (G := G) w →
          IsConsequenceOfExponent p w := by
  sorry

end Kourovka.«19.111»
