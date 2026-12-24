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
# Rainbow Turán densities are algebraic

A graph system is a tuple $G = (G_1, \dots, G_k)$ of graphs on a common vertex set. A graph $H$ is a
rainbow subgraph of $G$ if its edges can be assigned distinct indices $i$ so that each edge lies in
the corresponding $G_i$. The rainbow Turán number $\mathrm{ex}^*_k(n, H)$ is the largest $m$ such
that some $n$-vertex graph system with every $|E(G_i)| \ge m$ has no rainbow copy of $H$, and the
rainbow Turán density is $\pi^*_k(H) = \lim \mathrm{ex}^*_k(n, H) / C(n, 2)$. The limit exists for
every $H$, and unlike the classical Turán density it can be irrational.

Im, Kim, Lee and Seo conjecture that $\pi^*_k(H)$ is always an algebraic number, and prove this when
$H$ is a tree.

*Reference:* [On rainbow Turán Densities of Trees](https://arxiv.org/abs/2312.15956)

**On rainbow Turán Densities of Trees**
by *Seonghyuk Im, Jaehoon Kim, Hyunwoo Lee and Haesong Seo*
-/

@[expose] public section

open Filter Topology

namespace Arxiv.«2312.15956»

/-- `H` has a rainbow copy in the graph system `G`: there is an injective map `f` of the vertices of
`H` and an injective assignment $\psi$ of indices to the edges of `H` such that each edge $\{a, b\}$
of `H` is sent to an edge of the graph $G_{\psi(\{a, b\})}$. -/
def IsRainbowCopy {W V : Type*} {k : ℕ} (H : SimpleGraph W) (G : Fin k → SimpleGraph V) : Prop :=
  ∃ f : W → V, Function.Injective f ∧
    ∃ ψ : H.edgeSet → Fin k, Function.Injective ψ ∧
      ∀ (a b : W) (h : H.Adj a b),
        (G (ψ ⟨s(a, b), h⟩)).Adj (f a) (f b)

/-- The rainbow Turán number $\mathrm{ex}^*_k(n, H)$: the largest `m` such that some graph system of
`k` graphs on `n` vertices, each with at least `m` edges, has no rainbow copy of `H`. -/
noncomputable def rainbowEx {W : Type*} (k n : ℕ) (H : SimpleGraph W) : ℕ :=
  sSup {m | ∃ G : Fin k → SimpleGraph (Fin n),
    (∀ i, m ≤ (G i).edgeSet.ncard) ∧ ¬ IsRainbowCopy H G}

/-- The rainbow Turán density $\pi^*_k(H) = \lim \mathrm{ex}^*_k(n, H) / C(n, 2)$ exists and is an
algebraic number. -/
def RainbowTuranDensityAlgebraic {W : Type*} (k : ℕ) (H : SimpleGraph W) : Prop :=
  ∃ π : ℝ, Tendsto (fun n : ℕ => (rainbowEx k n H : ℝ) / (n.choose 2 : ℝ)) atTop (𝓝 π) ∧
    IsAlgebraic ℚ π

/-- **Conjecture (Im–Kim–Lee–Seo).** For every $k \ge 1$ and every finite graph $H$, the rainbow
Turán density $\pi^*_k(H)$ is an algebraic number. -/
@[category research open, AMS 5]
theorem rainbow_turan_density_algebraic (k : ℕ) (hk : 0 < k) {W : Type} [Finite W]
    (H : SimpleGraph W) : RainbowTuranDensityAlgebraic k H := by
  sorry

/-- The conjecture holds when $H$ is a tree. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000086"]
theorem rainbow_turan_density_tree_algebraic (k : ℕ) (hk : 0 < k) {W : Type} [Finite W]
    (T : SimpleGraph W) (hT : T.IsTree) : RainbowTuranDensityAlgebraic k T := by
  sorry

end Arxiv.«2312.15956»
