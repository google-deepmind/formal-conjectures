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
# Mathoverflow 515019: Finite orbits under $\mathrm{PGL}_2$

Let $K$ be an algebraically closed field of characteristic $0$, and let $\mathrm{PGL}_2(K)$ act on
$\mathbb{P}^1(K)$. Is it true that for all sufficiently large $n$ (for instance $n = 8$?)
there is a finite set $\Delta \subseteq \mathbb{P}^1(K)$ of $n$ points such that for every
$m \ge 1$ and any distinct $g_1, \ldots, g_m \in \mathrm{PGL}_2(K)$, some point of
$\mathbb{P}^1(K)$ lies in exactly one of the sets $g_1(\Delta), \ldots, g_m(\Delta)$?

The comments confirm that $m$ is universally quantified over $m \ge 1$, and that "appears in
exactly one of the sets" means that for some $i$ there is a point of
$g_i(\Delta) \setminus \bigcup_{j \ne i} g_j(\Delta)$. The asker expects the property for a
general $\Delta$; the question as posed asks for existence of some $\Delta$.

*References:*
- [mathoverflow/515019](https://mathoverflow.net/questions/515019)
-/

@[expose] public section

namespace Mathoverflow515019

open scoped LinearAlgebra.Projectivization MatrixGroups

/-- Some point of $\mathbb{P}^1(K)$ lies in exactly one of the sets $g_i(\Delta)$. -/
def HasPrivatePoint {K : Type*} [Field K] {m : ℕ} (Δ : Finset (ℙ K (Fin 2 → K)))
    (g : Fin m → PGL(2, K)) : Prop :=
  ∃ x : ℙ K (Fin 2 → K), ∃! i : Fin m,
    x ∈ (fun y ↦ g i • y) '' (Δ : Set (ℙ K (Fin 2 → K)))

/-- For all sufficiently large $n$, does some $n$-point set $\Delta \subseteq \mathbb{P}^1(K)$
have the property that for every $m \ge 1$ and all distinct $g_1, \ldots, g_m$, some point
lies in exactly one of the sets $g_i(\Delta)$?

The field $K$ is restricted to characteristic $0$: without this restriction the statement is false,
since over $\overline{\mathbb{F}_2}$ the points of any finite $\Delta$ lie in a finite subfield
$\mathbb{F}_q$, and the elements of the finite group $\mathrm{PGL}_2(\mathbb{F}_q)$ give a
counterexample. -/
@[category research open, question, AMS 5 14]
theorem mathoverflow_515019 :
    ∀ (K : Type*) [Field K] [IsAlgClosed K] [CharZero K],
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ Δ : Finset (ℙ K (Fin 2 → K)), Δ.card = n ∧
          ∀ m : ℕ, 1 ≤ m → ∀ g : Fin m → PGL(2, K), Function.Injective g →
            HasPrivatePoint Δ g := by
  sorry

end Mathoverflow515019
