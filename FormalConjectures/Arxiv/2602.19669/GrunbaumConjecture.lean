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
# Grünbaum's conjecture on longest cycles and paths

Let $\Gamma(n; k)$ be the class of graphs of order `n` whose longest cycle has $n - k$ vertices, and
in which every induced subgraph of order $n - k$ is Hamiltonian. For $k = 1$ this is the class of
hypohamiltonian graphs. Let $\Pi(n; k)$ be the analogous class in which "Hamiltonian" is replaced
by "traceable" and the longest cycle by the longest path. Grünbaum conjectured in 1974 that both
classes are empty for all $n > k \ge 2$. Kashima, Ozeki and Zhang show that $\Gamma(n; k)$ is empty
for $n < k^2 + 2k + 3$ and $\Pi(n; k)$ is empty for $n < k^2 + 2k + 2$.

*Reference:* [arxiv/2602.19669](https://arxiv.org/abs/2602.19669)
**A Note on Grünbaum's Conjecture about Longest Cycles and Paths**
by *Masaki Kashima, Kenta Ozeki, Leilei Zhang*
-/

@[expose] public section

namespace Arxiv.«2602.19669»

variable {V : Type*}

/-- The graph `G` has no cycle with more than `m` vertices. -/
def NoCycleLongerThan (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ m

/-- The graph `G` has no path with more than `m` vertices. -/
def NoPathLongerThan (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ (u v : V) (p : G.Walk u v), p.IsPath → p.length + 1 ≤ m

/-- The induced subgraph of `G` on the vertex set `S` is Hamiltonian: some cycle of `G` has
exactly the vertices of `S`. -/
def InducedHamiltonian [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.support.toFinset = S

/-- The induced subgraph of `G` on the vertex set `S` is traceable: some path of `G` has exactly
the vertices of `S`. -/
def InducedTraceable [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.toFinset = S

/-- **Grünbaum's conjecture** (1974), cycle version: for $n > k \ge 2$ there is no graph on `n`
vertices with longest cycle of $n - k$ vertices in which every induced subgraph on $n - k$
vertices is Hamiltonian. The longest cycle has at least $n - k$ vertices as soon as one such
induced subgraph is Hamiltonian, so the circumference condition is the upper bound. -/
@[category research open, AMS 5]
theorem grunbaum_cycles (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) (G : SimpleGraph (Fin n)) :
    ¬ ((∀ S : Finset (Fin n), S.card = n - k → InducedHamiltonian G S) ∧
      NoCycleLongerThan G (n - k)) := by
  sorry

/-- **Grünbaum's conjecture** (1974), path version: for $n > k \ge 2$ there is no graph on `n`
vertices with longest path of $n - k$ vertices in which every induced subgraph on $n - k$
vertices is traceable.

The singleton case $n - k = 1$ is excluded by $2 \le n - k$. For example, for $n = 3$, $k = 2$ and
the edgeless graph, every one-vertex induced subgraph is traceable by the trivial walk and no path
has more than one vertex, so the statement would fail. For $n - k \ge 2$, any two vertices lie in a
common traceable induced subgraph, so connectivity already follows. -/
@[category research open, AMS 5]
theorem grunbaum_paths (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) (hnk : 2 ≤ n - k)
    (G : SimpleGraph (Fin n)) :
    ¬ ((∀ S : Finset (Fin n), S.card = n - k → InducedTraceable G S) ∧
      NoPathLongerThan G (n - k)) := by
  sorry

end Arxiv.«2602.19669»
