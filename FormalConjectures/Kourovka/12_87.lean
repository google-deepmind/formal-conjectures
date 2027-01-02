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
# Problem 12.87

by V. I. Trofimov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 12.87.
-/

@[expose] public section

namespace Kourovka.«12.87»

/-- The automorphism group of a simple graph, as a group of permutations of its vertices. -/
def autGroup {V : Type*} (Γ : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ a b, Γ.Adj (σ a) (σ b) ↔ Γ.Adj a b}
  one_mem' := by intro a b; rfl
  mul_mem' := by
    intro σ τ hσ hτ a b
    exact (hσ (τ a) (τ b)).trans (hτ a b)
  inv_mem' := by
    intro σ hσ a b
    have h := hσ (σ⁻¹ a) (σ⁻¹ b)
    simpa using h.symm

/-- The factor graph of $\Gamma$ by a partition $\sigma$: distinct blocks are adjacent when some
edge of $\Gamma$ joins them. -/
def factorGraph {V : Type*} (Γ : SimpleGraph V) (σ : Setoid V) : SimpleGraph (Quotient σ) where
  Adj A B := A ≠ B ∧ ∃ a b, Quotient.mk σ a = A ∧ Quotient.mk σ b = B ∧ Γ.Adj a b
  symm := ⟨by
    rintro A B ⟨hne, a, b, ha, hb, hab⟩
    exact ⟨hne.symm, b, a, hb, ha, hab.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph obtained from $\Gamma$ by joining distinct vertices at distance at most $n$. -/
noncomputable def distancePower {V : Type*} (Γ : SimpleGraph V) (n : ℕ) : SimpleGraph V where
  Adj a b := a ≠ b ∧ Γ.edist a b ≤ n
  symm := ⟨by
    rintro a b ⟨hne, h⟩
    exact ⟨hne.symm, by rwa [SimpleGraph.edist_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/--
Let $\Gamma$ be a connected undirected simple graph whose automorphism group acts transitively on
its vertices. Is at least one of the following true?
1. A vertex stabilizer in $\operatorname{Aut}(\Gamma)$ is finite.
2. $\operatorname{Aut}(\Gamma)$ preserves a partition $\sigma$ into finite blocks such that a
   vertex stabilizer in the full automorphism group of $\Gamma/\sigma$ is finite.
3. For some natural number $n$, joining distinct vertices at distance at most $n$ produces a
   graph containing a regular tree of valency $3$ as a subgraph.

By vertex transitivity, the choice of vertex in the first two conditions does not matter.
The partition in the second condition is allowed to be trivial; this does not change the
disjunction, since singleton blocks recover the first condition and a single finite block
implies that the graph is finite.
-/
@[category research open, question, AMS 5 20]
theorem kourovka_12_87 :
    ∀ (V : Type) (Γ : SimpleGraph V), Γ.Connected →
      (∀ u v : V, ∃ g : autGroup Γ, (g : Equiv.Perm V) u = v) →
      (∃ v : V, {g : autGroup Γ | (g : Equiv.Perm V) v = v}.Finite) ∨
      (∃ σ : Setoid V,
        (∀ A : Quotient σ, {v : V | Quotient.mk σ v = A}.Finite) ∧
        (∀ g : autGroup Γ, ∀ a b : V,
          σ.r a b ↔ σ.r ((g : Equiv.Perm V) a) ((g : Equiv.Perm V) b)) ∧
        (∃ A : Quotient σ,
          {g : autGroup (factorGraph Γ σ) | (g : Equiv.Perm (Quotient σ)) A = A}.Finite)) ∨
      (∃ (n : ℕ) (W : Type) (T : SimpleGraph W) (f : W → V),
        T.IsTree ∧ (∀ w : W, (T.neighborSet w).ncard = 3) ∧
        Function.Injective f ∧ ∀ a b : W, T.Adj a b → (distancePower Γ n).Adj (f a) (f b)) := by
  sorry

/-- Every edge of a graph is an edge of its distance-$1$ graph. -/
@[category test, AMS 5]
theorem le_distancePower_one {V : Type*} (Γ : SimpleGraph V) : Γ ≤ distancePower Γ 1 := by
  intro a b h
  exact ⟨h.ne, by simp [SimpleGraph.edist_eq_one_iff_adj.mpr h]⟩

end Kourovka.«12.87»
