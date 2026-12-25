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
# Kühnel's conjecture on embeddings of $k$-complexes into $2k$-manifolds

Kühnel conjectured a higher-dimensional form of the Heawood inequality: the $k$-skeleton of an
$n$-simplex embeds into a closed $(k-1)$-connected $2k$-manifold only when the middle
$mathbb{Z}/2$-Betti number is large enough. For $k = 1$ the bound is the Heawood inequality, and
for vanishing middle Betti number it is the van Kampen–Flores theorem. The conjecture is known in
those cases and remains open for $k > 1$.

Note that $mathbb{Z}/2$-coefficients are essential when non-orientable manifolds are allowed: the
six-vertex triangulation of $\mathbb{R}P^2$ contains the complete graph $K_6$ ($k = 1, n = 5$),
while $b_1(\mathbb{R}P^2; \mathbb{Q}) = 0$ and $\beta_1(\mathbb{R}P^2; \mathbb{Z}/2) = 1$.

*References:*
* W. Kühnel, *Manifolds in the skeletons of convex polytopes, tightness, and generalized Heawood
  inequalities*, NATO ASI Ser. C **440** (1994), Conjecture B.
* P. Paták and M. Tancer, *Embeddings of $k$-complexes into $2k$-manifolds*,
  Discrete Comput. Geom. **71** (2024), 960–991.
* S. Dzhenzher and A. Skopenkov, *A quadratic estimation for the Kühnel conjecture on embeddings*,
  arXiv:2208.04188, Conjecture 1.3.
-/

@[expose] public section

open scoped Topology

namespace KuhnelEmbeddingConjecture

/-- The geometric realization of the $k$-skeleton of the $n$-simplex, inside $\mathbb{R}^{n+1}$. -/
def SimplexSkeletonRealization (n k : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
    (Finset.univ.filter fun i => x i ≠ 0).card ≤ k + 1}

/-- The $k$-skeleton of the $n$-simplex embeds topologically into `M`. -/
def HasTopologicalEmbedding (n k : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ f : SimplexSkeletonRealization n k → M, Topology.IsEmbedding f

/-- Path-connectedness together with vanishing homotopy groups in degrees `1` through `m`. -/
def IsConnectedUpTo (m : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧
    ∀ (j : ℕ), 1 ≤ j → j ≤ m → ∀ x : X, Subsingleton (π_ j X x)

/-- A closed (compact, connected, Hausdorff) $2k$-manifold. -/
structure Closed2kManifold (k : ℕ) where
  /-- The underlying space. -/
  carrier : Type
  topology : TopologicalSpace carrier
  t2 : T2Space carrier
  compact : CompactSpace carrier
  charted : ChartedSpace (EuclideanSpace ℝ (Fin (2 * k))) carrier
  connected : PathConnectedSpace carrier

/-- The middle $\mathbb{Z}/2$-Betti number $\dim_{\mathbb{Z}/2} H_k(M; \mathbb{Z}/2)$ of a
closed $2k$-manifold, defined via singular homology. -/
noncomputable def middleBettiZ2 {k : ℕ} (M : Closed2kManifold k) : ℕ :=
  letI := M.topology
  Module.finrank (ZMod 2)
    (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} (ZMod 2)) k).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M.carrier))

/-- The Kühnel numerical bound. -/
def kuhnelBound (n k β : ℕ) : Prop :=
  Nat.choose (n - k - 1) (k + 1) ≤ Nat.choose (2 * k + 1) (k + 1) * β

/-- A finite triangulation of a space, as a downward-closed complex with a realization homeomorphic
to the space. -/
structure FiniteTriangulation (M : Type*) [TopologicalSpace M] where
  vertices : ℕ
  faces : Finset (Finset (Fin vertices))
  nonempty_face : ∀ σ ∈ faces, σ.Nonempty
  down_closed : ∀ σ ∈ faces, ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ faces
  realizationHomeomorph :
    {x : Fin vertices → ℝ //
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ Finset.univ.filter (fun i => x i ≠ 0) ∈ faces} ≃ₜ M

/-- The triangulation contains a subcomplex isomorphic to the $k$-skeleton of the $n$-simplex. -/
def ContainsSkeleton {M : Type*} [TopologicalSpace M] (T : FiniteTriangulation M) (n k : ℕ) :
    Prop :=
  ∃ ι : Fin (n + 1) ↪ Fin T.vertices,
    ∀ σ : Finset (Fin (n + 1)), σ.Nonempty → σ.card ≤ k + 1 → σ.image ι ∈ T.faces

/--
**Kühnel's embedding conjecture.**

If the $k$-skeleton of the $n$-simplex embeds into a closed $(k-1)$-connected $2k$-manifold, then
$\binom{n-k-1}{k+1} \le \binom{2k+1}{k+1}\beta_k(M; \mathbb{Z}/2)$, where
$\beta_k(M; \mathbb{Z}/2) = \dim_{\mathbb{Z}/2} H_k(M; \mathbb{Z}/2)$.
-/
@[category research open, AMS 5 57]
theorem kuhnel_embedding_conjecture (k n : ℕ) (hk : 1 ≤ k) (M : Closed2kManifold k) :
    letI := M.topology
    IsConnectedUpTo (k - 1) M.carrier →
      HasTopologicalEmbedding n k M.carrier →
        kuhnelBound n k (middleBettiZ2 M) := by
  sorry

/--
**Kühnel's conjecture for simplicial embeddings (Conjecture B).**

If a finite triangulation of a closed $2k$-manifold contains the $k$-skeleton of the $n$-simplex,
then $\binom{n-k-1}{k+1} \le \binom{2k+1}{k+1} \beta_k(M; \mathbb{Z}/2)$.
-/
@[category research open, AMS 5 57]
theorem kuhnel_simplicial_embedding_conjecture (k n : ℕ) (hk : 1 ≤ k) (M : Closed2kManifold k) :
    letI := M.topology
    ∀ T : FiniteTriangulation M.carrier, ContainsSkeleton T n k →
      kuhnelBound n k (middleBettiZ2 M) := by
  sorry

/-- If `n ≤ 2k+1`, the Kühnel bound holds for every middle Betti number. -/
@[category test, AMS 5 57]
theorem kuhnelBound_of_le {n k β : ℕ} (h : n ≤ 2 * k + 1) : kuhnelBound n k β := by
  have hlt : n - k - 1 < k + 1 := by omega
  simp [kuhnelBound, Nat.choose_eq_zero_of_lt hlt]

/-- For vanishing middle Betti number, the Kühnel bound is the van Kampen–Flores threshold. -/
@[category test, AMS 5 57]
theorem kuhnelBound_zero_iff {n k : ℕ} (_hk : 1 ≤ k) :
    kuhnelBound n k 0 ↔ n ≤ 2 * k + 1 := by
  constructor
  · intro h
    have hchoose : Nat.choose (n - k - 1) (k + 1) = 0 := by
      simpa [kuhnelBound] using h
    have hlt : n - k - 1 < k + 1 := Nat.choose_eq_zero_iff.1 hchoose
    omega
  · exact kuhnelBound_of_le

/-- For surfaces, the Kühnel bound is the classical Heawood inequality. -/
@[category test, AMS 5 57]
theorem kuhnelBound_k_one (n g : ℕ) :
    kuhnelBound n 1 (2 * g) ↔ (n - 2) * (n - 3) ≤ 12 * g := by
  have hchoose : Nat.choose (n - 1 - 1) (1 + 1) = Nat.choose (n - 2) 2 := by
    simp [Nat.sub_sub]
  have hthree : Nat.choose (2 * 1 + 1) (1 + 1) = 3 := by
    norm_num
  have heven : 2 * Nat.choose (n - 2) 2 = (n - 2) * (n - 3) := by
    rw [Nat.choose_two_right]
    have hmul : 2 ∣ (n - 2) * (n - 2 - 1) := by
      simpa [Nat.mul_comm] using Nat.two_dvd_mul_sub_one (n - 2)
    rw [Nat.mul_div_cancel' hmul]
    simp [Nat.sub_sub]
  constructor
  · intro h
    have h' : Nat.choose (n - 2) 2 ≤ 3 * (2 * g) := by
      simpa [kuhnelBound, hchoose, hthree] using h
    have := Nat.mul_le_mul_left 2 h'
    rw [heven] at this
    convert this using 1
    ring
  · intro h
    have h' : 2 * Nat.choose (n - 2) 2 ≤ 2 * (3 * (2 * g)) := by
      rw [heven]
      convert h using 1
      ring
    have : Nat.choose (n - 2) 2 ≤ 3 * (2 * g) :=
      Nat.le_of_mul_le_mul_left h' (by norm_num)
    simpa [kuhnelBound, hchoose, hthree]

/-- The Kühnel bound is monotone in the middle Betti number. -/
@[category test, AMS 5 57]
theorem kuhnelBound_mono_betti {n k β β' : ℕ} (hβ : β ≤ β') (h : kuhnelBound n k β) :
    kuhnelBound n k β' :=
  h.trans (Nat.mul_le_mul_left _ hβ)

/-- Every vertex of the simplex lies in the realization of every skeleton. -/
@[category test, AMS 5 57]
theorem simplexSkeletonRealization_nonempty (n k : ℕ) (i : Fin (n + 1)) :
    (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) ∈ SimplexSkeletonRealization n k := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  · simp
  · have hfilter :
        (Finset.univ.filter fun j : Fin (n + 1) =>
          (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j ≠ 0) = {i} := by
      ext j
      simp [Pi.single_apply]
    rw [hfilter]
    simp

end KuhnelEmbeddingConjecture
