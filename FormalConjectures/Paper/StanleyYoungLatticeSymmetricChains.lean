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
# Stanley's symmetric chain conjecture for Young's lattice

Young's lattice $L(m, n)$ is the poset of integer partitions with at most $m$ parts, each of size
at most $n$, ordered by inclusion of Young diagrams. Stanley conjectured that $L(m, n)$ has a
symmetric chain decomposition: a partition into saturated chains that are symmetric about the
middle rank. Explicit decompositions are known when $\min(m, n)$ is small. The general question
remains open.

*References:*
* [Sta80] Stanley, R. P. (1980). "Weyl groups, the hard Lefschetz theorem, and the Sperner
  property." *SIAM J. Algebraic Discrete Methods* 1, pp. 168--184.
* [West](https://www.dwest.web.illinois.edu/openp/index.html), *$L(m,n)$*
* [Wen24] Wen, X. (2024). "A symmetric chain decomposition of $L(5, n)$."
  *Enumer. Comb. Appl.* 4, S2R5.
* [Wen26] Wen, X. (2026). "A symmetric chain decomposition of $L(6, n)$."
  [arXiv:2604.23042](https://arxiv.org/abs/2604.23042)
* [Dor26] Dorward, R. (2026). "On the number of symmetric chain decompositions of the minuscule
  lattices $L(m, n)$ and $M(n)$." [arXiv:2606.15891](https://arxiv.org/abs/2606.15891)
-/

@[expose] public section

open Finset

namespace StanleyYoungLatticeSymmetricChains

/-- An element of Young's lattice $L(m, n)$, recorded as a weakly increasing $m$-tuple of parts
in $\{0, \ldots, n\}$. Leading zeros pad a partition with fewer than $m$ parts. -/
abbrev YoungLattice (m n : ℕ) :=
  { f : Fin m → Fin (n + 1) // Monotone f }

instance (m n : ℕ) : DecidablePred fun f : Fin m → Fin (n + 1) => Monotone f := fun f =>
  decidable_of_iff (∀ a b : Fin m, a ≤ b → f a ≤ f b)
    ⟨fun h _ _ hab => h _ _ hab, fun h _ _ hab => h hab⟩

instance (m n : ℕ) : Fintype (YoungLattice m n) :=
  inferInstance

instance (m n : ℕ) : DecidableEq (YoungLattice m n) :=
  inferInstance

/-- The rank of a partition is the number of boxes in its Young diagram. -/
def rank {m n : ℕ} (x : YoungLattice m n) : ℕ :=
  ∑ i, (x.1 i : ℕ)

/-- The empty partition, of rank $0$. -/
def bot (m n : ℕ) : YoungLattice m n :=
  ⟨fun _ => 0, monotone_const⟩

/-- The full $m \times n$ rectangle, of rank $mn$. -/
def top (m n : ℕ) : YoungLattice m n :=
  ⟨fun _ => Fin.last n, monotone_const⟩

/-- A finite chain is saturated when every covering step inside the chain is a cover of the
ambient poset. -/
def IsSaturatedChain {α : Type*} [PartialOrder α] (C : Finset α) : Prop :=
  C.Nonempty ∧ IsChain (· ≤ ·) (C : Set α) ∧
    ∀ ⦃x y⦄, x ∈ C → y ∈ C → x < y →
      (∀ z ∈ C, ¬ (x < z ∧ z < y)) → x ⋖ y

/-- A saturated chain of $L(m, n)$ is symmetric when the ranks of its least and greatest elements
sum to $mn$. -/
def IsSymmetricChain (m n : ℕ) (C : Finset (YoungLattice m n)) : Prop :=
  IsSaturatedChain C ∧
    ∃ x ∈ C, ∃ y ∈ C,
      (∀ z ∈ C, x ≤ z) ∧ (∀ z ∈ C, z ≤ y) ∧ rank x + rank y = m * n

/-- A symmetric chain decomposition is a partition into saturated symmetric chains. -/
def IsSymmetricChainDecomposition (m n : ℕ)
    (𝒟 : Finset (Finset (YoungLattice m n))) : Prop :=
  (∀ C ∈ 𝒟, IsSymmetricChain m n C) ∧
    ∀ x : YoungLattice m n, ∃! C, C ∈ 𝒟 ∧ x ∈ C

/--
Does Young's lattice $L(m, n)$ have a symmetric chain decomposition for every $m$ and $n$?
-/
@[category research open, question, AMS 6]
theorem stanley_young_lattice_symmetric_chains :
    ∀ m n : ℕ, ∃ 𝒟 : Finset (Finset (YoungLattice m n)),
      IsSymmetricChainDecomposition m n 𝒟 := by
  sorry

end StanleyYoungLatticeSymmetricChains
