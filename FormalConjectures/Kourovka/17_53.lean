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
# Problem 17.53

by L. S. Kazarin

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.53.
-/

@[expose] public section

namespace Kourovka.«17.53»

/--
A group $G$ is *simply reducible* if every element of $G$ is conjugate to its inverse and the
tensor product of any two irreducible complex representations of $G$ is a direct sum of pairwise
non-isomorphic irreducible representations.
-/
def IsSimplyReducible (G : Type) [Group G] : Prop :=
  (∀ g : G, IsConj g g⁻¹) ∧
    ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ G V) (σ : Representation ℂ G W),
      ρ.IsIrreducible → σ.IsIrreducible →
        ∃ (k : ℕ) (U : Fin k → Type) (_ : ∀ i, AddCommGroup (U i))
          (_ : ∀ i, Module ℂ (U i)) (τ : ∀ i, Representation ℂ G (U i)),
          (∀ i, (τ i).IsIrreducible) ∧
          (∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j) ∧
          Nonempty ((ρ.tprod σ).Equiv (Representation.directSum τ))

/--
The group $G$ has a subnormal series of length $n$ with nilpotent factors:
$1 = S_0 \trianglelefteq S_1 \trianglelefteq \cdots \trianglelefteq S_n = G$.
-/
def HasNilpotentSeries (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∃ S : Fin (n + 1) → Subgroup G,
    S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧
      ∀ i : Fin n, S i.castSucc ≤ S i.succ ∧
        ∃ _ : ((S i.castSucc).subgroupOf (S i.succ)).Normal,
          Group.IsNilpotent ((S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))

/-- Is the nilpotent length of every finite soluble simply reducible group at most $5$? -/
@[category research open, question, AMS 20]
theorem kourovka_17_53.parts.i :
    ∀ (G : Type) (_ : Group G), Finite G → Group.IsSolvable G → IsSimplyReducible G →
      ∃ k ≤ 5, HasNilpotentSeries G k := by
  sorry

/-- Is the derived length of finite soluble simply reducible groups bounded by a constant $c$? -/
@[category research open, question, AMS 20]
theorem kourovka_17_53.parts.ii :
    ∃ c : ℕ, ∀ (G : Type) (_ : Group G), Finite G → Group.IsSolvable G →
      IsSimplyReducible G → Subgroup.derivedSeries G c = ⊥ := by
  sorry

end Kourovka.«17.53»
