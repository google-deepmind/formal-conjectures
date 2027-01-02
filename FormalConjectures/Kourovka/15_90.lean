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
# Problem 15.90

by V. I. Trofimov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.90.
-/

@[expose] public section

namespace Kourovka.«15.90»

/--
A directed path of length $m$ from $u$ to $v$ in $\Gamma$: a sequence of $m + 1$ distinct vertices
starting at $u$ and ending at $v$, with a directed edge between consecutive vertices.
-/
def HasDirectedPath {V : Type*} (Γ : Digraph V) (u v : V) (m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → V,
    Function.Injective f ∧ f 0 = u ∧ f (Fin.last m) = v ∧
      ∀ i : Fin m, Γ.Adj (f i.castSucc) (f i.succ)

/--
Let $\Gamma$ be an infinite directed graph. Suppose that $\Gamma$ admits a vertex-transitive group
of automorphisms, and that the underlying undirected graph is connected and of finite valency.
Does there exist a positive integer $k$ (possibly depending on $\Gamma$) such that for any positive
integer $n$ there is a directed path of length at most $k \cdot n$ in $\Gamma$ whose initial and
terminal vertices are at distance at least $n$ in the underlying undirected graph?

It is known that there exists a positive integer $k'$ (depending only on the valency of $\Gamma$)
such that for any positive integer $n$ there is a directed path of length at most $k' \cdot n^2$
whose initial and terminal vertices are at distance at least $n$ (V. I. Trofimov, Europ. J.
Combinatorics, 27, no. 5 (2006), 690–700).
-/
@[category research open, question, AMS 5 20]
theorem kourovka_15_90 :
    ∀ (V : Type) (Γ : Digraph V), Infinite V →
      (∀ u v : V, ∃ σ : Equiv.Perm V,
        σ u = v ∧ ∀ a b : V, Γ.Adj (σ a) (σ b) ↔ Γ.Adj a b) →
      Γ.toSimpleGraphInclusive.Connected →
      (∀ v : V, (Γ.toSimpleGraphInclusive.neighborSet v).Finite) →
      ∃ k : ℕ, 0 < k ∧
        ∀ n : ℕ, 0 < n →
          ∃ (u v : V) (m : ℕ),
            m ≤ k * n ∧ HasDirectedPath Γ u v m ∧
              (n : ℕ∞) ≤ Γ.toSimpleGraphInclusive.edist u v := by
  sorry

/-- Every vertex has a directed path of length zero to itself. -/
@[category test, AMS 5 20]
theorem hasDirectedPath_zero {V : Type*} (Γ : Digraph V) (u : V) :
    HasDirectedPath Γ u u 0 := by
  exact ⟨fun _ => u, fun a b _ => Fin.ext (by omega), rfl, rfl, fun i => Fin.elim0 i⟩

end Kourovka.«15.90»
