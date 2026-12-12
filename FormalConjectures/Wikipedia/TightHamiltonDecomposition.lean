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
# Tight Hamiltonian decompositions of complete uniform hypergraphs

A (tight) Hamiltonian cycle in the complete $k$-uniform hypergraph $K_n^{(k)}$ is a cyclic
ordering $v_0, \dots, v_{n-1}$ of its vertices. Its edges are the $n$ sets
$\{v_i, v_{i+1}, \dots, v_{i+k-1}\}$ of $k$ consecutive vertices, with indices mod $n$. A
Hamiltonian decomposition of $K_n^{(k)}$ is a partition of all $k$-subsets of the vertices into
the edge sets of Hamiltonian cycles [BS10].

Such a decomposition can exist only if $n$ divides $\binom{n}{k}$. Bailey and Stevens conjectured
that this condition is also sufficient when $n \ge 5$ and $2 \le k \le n - 2$ [BS10], [MR09]. For
$k = 2$ this is Walecki's theorem that $K_n$ has a Hamiltonian decomposition for every odd $n$.
For $k = 3$, decompositions are known for all admissible $n \le 32$ [MR09].

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Hamiltonian_decomposition)
- [BS10] Bailey, R. F. and Stevens, B., *Hamiltonian decompositions of complete k-uniform
  hypergraphs*. Discrete Math. 310 (2010), 3088-3095.
- [MR09] Meszka, M. and Rosa, A., *Decomposing complete 3-uniform hypergraphs into Hamiltonian
  cycles*. Australas. J. Combin. 45 (2009), 291-302.
-/

@[expose] public section

namespace TightHamiltonDecomposition

/-- The edge of the tight cycle with cyclic vertex order `c` that starts at position `i`: the set
`{c i, c (i + 1), ..., c (i + k - 1)}`, with positions taken mod `n`. -/
def tightEdge {n : ℕ} (k : ℕ) (c : Fin n → Fin n) (i : Fin n) : Finset (Fin n) :=
  (Finset.range k).image fun j ↦ c ⟨(i + j) % n, Nat.mod_lt _ i.pos⟩

/-- The cyclic orders `c 0, ..., c (m - 1)` form a Hamiltonian decomposition of $K_n^{(k)}$: each
`c j` lists every vertex exactly once, and every `k`-subset of the vertices is the edge of exactly
one cycle at exactly one starting position. -/
def IsTightHamiltonDecomposition {n m : ℕ} (k : ℕ) (c : Fin m → Fin n → Fin n) : Prop :=
  (∀ j, (c j).Bijective) ∧ ∀ e : Finset (Fin n), e.card = k →
    (Finset.univ.filter fun p : Fin m × Fin n ↦ tightEdge k (c p.1) p.2 = e).card = 1

/-- Sanity check: the orders $(0, 1, 2, 3, 4)$ and $(0, 2, 4, 1, 3)$ decompose $K_5$. -/
@[category test, AMS 5]
theorem isTightHamiltonDecomposition_five_two :
    IsTightHamiltonDecomposition (n := 5) 2 ![id, fun i ↦ 2 * i] := by
  unfold IsTightHamiltonDecomposition tightEdge
  decide

/--
**Bailey–Stevens conjecture.** Let $n \ge 5$ and $2 \le k \le n - 2$. Then $K_n^{(k)}$ has a
Hamiltonian decomposition into tight cycles if and only if $n$ divides $\binom{n}{k}$
[BS10], [MR09].
-/
@[category research open, AMS 5]
theorem bailey_stevens_conjecture (n k : ℕ) (hn : 5 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 2) :
    (∃ (m : ℕ) (c : Fin m → Fin n → Fin n), IsTightHamiltonDecomposition k c) ↔
      n ∣ n.choose k := by
  sorry

end TightHamiltonDecomposition
