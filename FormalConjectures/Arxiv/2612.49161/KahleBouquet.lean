/-
Copyright 2027 The Formal Conjectures Authors.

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
# Kahle's bouquet-of-spheres conjecture for random flag complexes

* [Ka14] Matthew Kahle, [Sharp vanishing thresholds for cohomology of random flag
  complexes](https://arxiv.org/abs/1207.0149), Conjecture 5.2.
* [Me26] Meet Mehta, [Integer homology of random flag complexes and bouquets of
  3-spheres](https://arxiv.org/abs/2612.49161v1), Conjecture 1.1 and Corollary 1.3.
-/

@[expose] public section

namespace Arxiv.«2612.49161»

open Filter
open scoped Topology ContinuousMap

/-- The geometric realization of the flag complex of $G$ in barycentric coordinates.
A point of the standard simplex belongs to this subspace exactly when its support is a clique. -/
def flagRealization {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ G.IsClique (Function.support x)}

/-- A bouquet of $b$ copies of $S^k$. Each block contains a unit sphere through the
origin, centered at the first basis vector. At most one block is nonzero, so the spheres
meet only at the origin. For $b = 0$ the space is a point. -/
def bouquet (k b : ℕ) : Set (Fin b → EuclideanSpace ℝ (Fin (k + 1))) :=
  {x | (Function.support x).Subsingleton ∧
    ∀ i, x i ∈ Metric.sphere (EuclideanSpace.single 0 1) 1}

/-- The event that the flag complex has the homotopy type of a finite bouquet of
$k$-spheres. The number of spheres may depend on the sampled graph. -/
def bouquetEvent (n k : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | ∃ b : ℕ, Nonempty (↥(flagRealization G) ≃ₕ ↥(bouquet k b))}

/-- **Kahle's bouquet-of-spheres conjecture** [Ka14, Conjecture 5.2], as stated in
[Me26, Conjecture 1.1]. Fix $k \ge 3$ and $\varepsilon > 0$. If eventually
$n^{-1/k+\varepsilon} \le p(n) \le n^{-1/(k+1)-\varepsilon}$, the flag complex of
$G(n,p(n))$ is homotopy equivalent to a bouquet of $k$-spheres with high probability. -/
@[category research open, AMS 5 55 60]
theorem kahle_bouquet (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (hε : 0 < ε) (p : ℕ → unitInterval)
    (hp : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-1 / (k : ℝ) + ε) ≤ (p n : ℝ) ∧
      (p n : ℝ) ≤ (n : ℝ) ^ (-1 / ((k : ℝ) + 1) - ε)) :
    Tendsto (fun n ↦ SimpleGraph.binomialRandom (Fin n) (p n) (bouquetEvent n k))
      atTop (𝓝 1) := by
  sorry

/-- The homotopy conclusion of [Me26, Corollary 1.3] holds for $k = 3$ in the
smaller window $n^{-2/7+\varepsilon} \le p(n) \le n^{-1/4-\varepsilon}$. -/
@[category research solved, AMS 5 55 60]
theorem kahle_bouquet.variants.three (ε : ℝ) (hε : 0 < ε) (p : ℕ → unitInterval)
    (hp : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-2 / 7 + ε) ≤ (p n : ℝ) ∧
      (p n : ℝ) ≤ (n : ℝ) ^ (-1 / 4 - ε)) :
    Tendsto (fun n ↦ SimpleGraph.binomialRandom (Fin n) (p n) (bouquetEvent n 3))
      atTop (𝓝 1) := by
  sorry

end Arxiv.«2612.49161»
