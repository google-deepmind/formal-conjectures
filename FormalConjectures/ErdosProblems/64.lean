/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 64

*References:*
- [erdosproblems.com/64](https://www.erdosproblems.com/64)
- [Ca25] Carr, A., *Cycles of Length 4 or 8 in Graphs with Diameter 2 and Minimum Degree at Least
  3*, [arXiv:2508.19302](https://arxiv.org/abs/2508.19302) (2025).
- [Te26] Temeller, M. C., *Partial result on Erdős #64: graphs of diameter ≤ 3 and minimum degree
  ≥ 4 contain a 4-cycle or an 8-cycle* (2026),
  [GitHub](https://github.com/zey9310/zey9310-math/issues/1); proof claim 383 on
  [erdosproblems.com/forum/thread/64/proof-claims](https://www.erdosproblems.com/forum/thread/64/proof-claims).
- [DuDu26] Ducoffe, G. and Dumitru, B., *Towards a more structured search for Erdős-Gyárfás
  counter-examples*, [arXiv:2609.28594](https://arxiv.org/abs/2609.28594) (2026).
- [Ga26] Garcia, D., *Small graphs without power-of-two cycles: a lower bound of 24, a correction
  to a construction of Exoo, and explicit bounds for f(k)*,
  [arXiv:2609.04686](https://arxiv.org/abs/2609.04686) (2026).
- [Vos26] Voskresenskii, A., *Erdős Problem #64 (Power-of-Two Cycles): Bipartite
  Minimal-Counterexample Connectivity, L_2 Matching Injection, and Two-Attachment Gadget
  Equivalence* (2026),
  https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000019&version=1.
-/

@[expose] public section

namespace Erdos64

open Finset

universe u

/--
Does every finite graph with minimum degree at least $3$
contain a cycle of length $2^k$ for some $k \geq 2$?
-/
@[category research open, question, AMS 5]
theorem erdos_64 :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 3 → ∃ (k : ℕ) (v : V) (c : G.Walk v v),
            k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  sorry

/--
The case of minimum degree at least $4$ and diameter at most $3$, proved by Temeller [Te26]: such a
graph contains a cycle of length $4$ or $8$. This extends Carr's theorem for diameter $2$ [Ca25].
Diameter at most $3$ is written as `G.ediam ≤ 3`; a disconnected graph has infinite `ediam`, so the
hypothesis includes connectivity.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000017"]
theorem erdos_64.variants.minDegree_ge_four_ediam_le_three_four_or_eight :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 4 → G.ediam ≤ 3 → ∃ (v : V) (c : G.Walk v v),
            c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  sorry

/--
Consequently `erdos_64` holds for graphs of minimum degree at least $4$ and diameter at most $3$
[Te26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000017"]
theorem erdos_64.variants.minDegree_ge_four_ediam_le_three :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
        G.minDegree ≥ 4 → G.ediam ≤ 3 → ∃ (k : ℕ) (v : V) (c : G.Walk v v),
            k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k := by
  sorry

/--
Every minimal-order finite bipartite counterexample to `erdos_64` is connected and bridgeless
($2$-edge-connected). Proved and formalized in [Vos26], settling the bipartite
$2$-edge-connectivity conjecture posed by Ducoffe and Dumitru [DuDu26, Section 6].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000019&version=1"]
theorem erdos_64.variants.bipartite_min_counterexample_connected_and_bridgeless :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.IsBipartite →
      G.minDegree ≥ 3 →
      (¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      (∀ (W : Type*) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
        H.IsBipartite →
        H.minDegree ≥ 3 →
        (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
        Fintype.card V ≤ Fintype.card W) →
      G.Connected ∧ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := by
  sorry

/--
Every minimal-order finite bipartite counterexample to `erdos_64` of even order is
$2$-vertex-connected: `G` is connected and deleting any vertex `u` leaves a connected induced
subgraph `G.induce {v | v ≠ u}`. Proved and formalized in [Vos26] via $1$-clique-sums without edge
contractions, establishing the bipartite analog of [DuDu26, Corollary 2.4] (whose edge-contraction
proof does not apply directly to bipartite graphs).
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000019&version=1"]
theorem erdos_64.variants.bipartite_min_counterexample_even_biconnected :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.IsBipartite →
      G.minDegree ≥ 3 →
      (¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      (∀ (W : Type*) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
        H.IsBipartite →
        H.minDegree ≥ 3 →
        (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
        Fintype.card V ≤ Fintype.card W) →
      Even (Fintype.card V) →
      G.Connected ∧ ∀ u : V, (G.induce {v : V | v ≠ u}).Connected := by
  sorry

/--
In any lexicographically $(|V|, |E|)$-minimal finite counterexample to `erdos_64`, let $L_2$ be the
set of degree-$3$ vertices having exactly two neighbors of degree at least $4$ (following the
degree-$3$ partition of [DuDu26, Section 3.1]). Proved and formalized in [Vos26]: the induced
subgraph on $L_2$ has maximum degree at most $1$ and at most $|\{z \in V \mid \deg(z) = 4\}|$
edges.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000019&version=1"]
theorem erdos_64.variants.min_counterexample_l2_internal_matching_injection :
    ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj],
      G.minDegree ≥ 3 →
      (¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      (∀ (W : Type*) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
        H.minDegree ≥ 3 →
        (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
        Fintype.card V < Fintype.card W ∨
          (Fintype.card V = Fintype.card W ∧ #G.edgeFinset ≤ #H.edgeFinset)) →
      let L₂ : Finset V :=
        {v ∈ univ | G.degree v = 3 ∧ #{w ∈ G.neighborFinset v | 4 ≤ G.degree w} = 2}
      (∀ u ∈ L₂, #{v ∈ L₂ | G.Adj u v} ≤ 1) ∧
        #(G.induce (L₂ : Set V)).edgeFinset ≤ #{z ∈ univ | G.degree z = 4} := by
  sorry

/--
If every finite nonempty $3$-regular simple graph contains a cycle of length $2^k$ ($k \geq 2$),
then every finite cubic two-attachment gadget $(H, p, q)$ ($p \neq q$, $\deg(p) = \deg(q) = 2$,
all other vertices of degree $3$, $p$ and $q$ in the same component, and no cycle of length $2^k$
for $k \geq 2$) satisfies the strict path-length inequality $\max S_H(p, q) \geq 2 \min S_H(p, q) +
1$. Proved and formalized in [Vos26], giving a conditional sharpening of Garcia's two-attachment
gadget conjecture $\max S_H(p, q) \geq 2 \min S_H(p, q)$ [Ga26, Section 6].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000019&version=1"]
theorem erdos_64.variants.garcia_cubic_two_attachment_strict_of_cubic_erdos_64 :
    (∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
    ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (p q : W),
      p ≠ q →
      H.degree p = 2 →
      H.degree q = 2 →
      (∀ v : W, v ≠ p → v ≠ q → H.degree v = 3) →
      H.Reachable p q →
      (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      ∃ (P_min P_max : H.Walk p q),
        P_min.IsPath ∧ P_max.IsPath ∧
        (∀ P : H.Walk p q, P.IsPath → P_min.length ≤ P.length ∧ P.length ≤ P_max.length) ∧
        2 * P_min.length + 1 ≤ P_max.length := by
  sorry

/--
Proved and formalized in [Vos26]: `erdos_64` (restricted to universe `u`) is logically equivalent
to the generalized form of Garcia's two-attachment gadget conjecture
$\max S_H(p, q) \geq 2 \min S_H(p, q)$ [Ga26, Section 6] across finite two-attachment gadgets
$(H, p, q)$ with $\deg(p) = \deg(q) = 2$, internal degrees at least $3$, `H.Reachable p q`, and no
cycle of length $2^k$ ($k \geq 2$).
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000019&version=1"]
theorem erdos_64.variants.iff_garcia_general_two_attachment :
    (∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.minDegree ≥ 3 →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) ↔
    (∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (p q : W),
      p ≠ q →
      H.degree p = 2 →
      H.degree q = 2 →
      (∀ v : W, v ≠ p → v ≠ q → H.degree v ≥ 3) →
      H.Reachable p q →
      (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      ∃ (P_min P_max : H.Walk p q),
        P_min.IsPath ∧ P_max.IsPath ∧
        (∀ P : H.Walk p q, P.IsPath → P_min.length ≤ P.length ∧ P.length ≤ P_max.length) ∧
        2 * P_min.length ≤ P_max.length) := by
  sorry

/--
Proved and formalized in [Vos26]: `erdos_64` (restricted to universe `u`) is also logically
equivalent to the strict generalized two-attachment gadget bound
$\max S_H(p, q) \geq 2 \min S_H(p, q) + 1$ across finite two-attachment gadgets $(H, p, q)$ with
$\deg(p) = \deg(q) = 2$, internal degrees at least $3$, `H.Reachable p q`, and no cycle of length
$2^k$ ($k \geq 2$).
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000019&version=1"]
theorem erdos_64.variants.iff_garcia_general_two_attachment_strict :
    (∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      G.minDegree ≥ 3 →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) ↔
    (∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (p q : W),
      p ≠ q →
      H.degree p = 2 →
      H.degree q = 2 →
      (∀ v : W, v ≠ p → v ≠ q → H.degree v ≥ 3) →
      H.Reachable p q →
      (¬ ∃ (k : ℕ) (w : W) (c : H.Walk w w), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      ∃ (P_min P_max : H.Walk p q),
        P_min.IsPath ∧ P_max.IsPath ∧
        (∀ P : H.Walk p q, P.IsPath → P_min.length ≤ P.length ∧ P.length ≤ P_max.length) ∧
        2 * P_min.length + 1 ≤ P_max.length) := by
  sorry

-- TODO(firsching): add more context

end Erdos64
