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
# Recurrence of once-reinforced random walk on $\mathbb{Z}^2$

Once-reinforced random walk remembers which edges it has already crossed. An untraversed edge has
weight $1$, and a traversed edge has weight $1 + \delta$ with $\delta > 0$. From the current vertex
the walk chooses a nearest neighbour with probability proportional to the current edge weight.
Davis introduced the model in 1990 and proved that it is recurrent on $\mathbb{Z}$.

Sidoravicius conjectured that the walk is recurrent on $\mathbb{Z}^2$ for every $\delta > 0$, and
that for $d \ge 3$ it has a phase transition: transient for small reinforcement and recurrent for
large reinforcement. Elboim and Kozma proved transience for small reinforcement in dimension
$d \ge 6$. Collevecchio and Tarrès extended the small-reinforcement transience theorem to
$d \ge 4$. On $\mathbb{Z}^2$, recurrence for every $\delta > 0$ remains open.

The law of the walk is determined by its finite-dimensional distributions. A measure is the law of
once-reinforced random walk when every nearest-neighbour cylinder starting at the origin has mass
equal to the product of the successive transition probabilities.

*References:*
- [Da90] B. Davis, *Reinforced random walk*, Probab. Theory Related Fields 84 (1990), 203–229.
- [KSS21] D. Kious, B. Schapira and A. Singh, *Once reinforced random walk on
  $\mathbb{Z} \times \Gamma$*, Ann. Inst. Henri Poincaré Probab. Stat. 57 (2021), 2219–2242.
- [EK26] D. Elboim and G. Kozma, *Once-reinforced random walk in high dimensions*, 2026.
  arXiv:2601.17972.
- [CT26] A. Collevecchio and P. Tarrès, *Transience and diffusion for once-reinforced random walk
  on periodic lattices*, 2026. arXiv:2612.32408.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace OnceReinforcedRandomWalkZ2

/-- The four nearest neighbours of a lattice vertex. -/
def neighbors (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1), (v.1, v.2 - 1)}

/-- The undirected edges crossed by a finite path. -/
def traversedEdges : List (ℤ × ℤ) → Finset (Sym2 (ℤ × ℤ))
  | [] => ∅
  | [_] => ∅
  | u :: v :: rest => insert s(u, v) (traversedEdges (v :: rest))

/-- The current weight of the edge between `u` and `v`. -/
noncomputable def edgeWeight (δ : ℝ) (E : Finset (Sym2 (ℤ × ℤ))) (u v : ℤ × ℤ) : ℝ :=
  if s(u, v) ∈ E then 1 + δ else 1

/-- The current vertex of a path, or the origin if the path is empty. -/
def currentVertex (path : List (ℤ × ℤ)) : ℤ × ℤ :=
  path.getLast?.getD (0, 0)

/-- The once-reinforced transition probability from the end of `path` to `y`. -/
noncomputable def stepProb (δ : ℝ) (path : List (ℤ × ℤ)) (y : ℤ × ℤ) : ℝ :=
  let x := currentVertex path
  if y ∈ neighbors x then
    edgeWeight δ (traversedEdges path) x y /
      ∑ z ∈ neighbors x, edgeWeight δ (traversedEdges path) x z
  else 0

/-- The list of vertices of a finite path. -/
def pathList {n : ℕ} (p : Fin (n + 1) → ℤ × ℤ) : List (ℤ × ℤ) :=
  List.ofFn p

/-- The probability of a finite nearest-neighbour path under once-reinforced random walk. -/
noncomputable def pathProb (δ : ℝ) (n : ℕ) (p : Fin (n + 1) → ℤ × ℤ) : ℝ≥0∞ :=
  open scoped Classical in
  if p 0 ≠ (0, 0) then 0
  else if ∃ k : Fin n, p k.succ ∉ neighbors (p k.castSucc) then 0
  else
    ENNReal.ofReal <|
      ∏ k : Fin n, stepProb δ ((pathList p).take (k.1 + 1)) (p k.succ)

/-- The cylinder of trajectories that follow the finite path `p`. -/
def cylinder {n : ℕ} (p : Fin (n + 1) → ℤ × ℤ) : Set (ℕ → ℤ × ℤ) :=
  {X | ∀ k : Fin (n + 1), X k = p k}

/-- A probability measure is the law of once-reinforced random walk with parameter `δ` when its
finite-dimensional distributions are given by `pathProb`. -/
def IsOrrwLaw (δ : ℝ) (μ : Measure (ℕ → ℤ × ℤ)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ n : ℕ, ∀ p : Fin (n + 1) → ℤ × ℤ, μ (cylinder p) = pathProb δ n p

@[category API, AMS 60]
lemma neighbors_ne_self (v : ℤ × ℤ) : v ∉ neighbors v := by
  rcases v with ⟨x, y⟩
  simp [neighbors]
  omega

@[category API, AMS 60]
lemma edgeWeight_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (E : Finset (Sym2 (ℤ × ℤ))) (u v : ℤ × ℤ) :
    0 ≤ edgeWeight δ E u v := by
  dsimp [edgeWeight]
  split_ifs <;> linarith

@[category API, AMS 60]
lemma edgeWeight_pos {δ : ℝ} (hδ : 0 ≤ δ) (E : Finset (Sym2 (ℤ × ℤ))) (u v : ℤ × ℤ) :
    0 < edgeWeight δ E u v := by
  dsimp [edgeWeight]
  split_ifs <;> linarith

@[category API, AMS 60]
lemma sum_edgeWeight_pos {δ : ℝ} (hδ : 0 ≤ δ) (E : Finset (Sym2 (ℤ × ℤ))) (x : ℤ × ℤ) :
    0 < ∑ z ∈ neighbors x, edgeWeight δ E x z := by
  have hne : (neighbors x).Nonempty := ⟨(x.1 + 1, x.2), by simp [neighbors]⟩
  refine Finset.sum_pos (fun z _ => edgeWeight_pos hδ E x z) hne

/-- Every lattice vertex has exactly four nearest neighbours. -/
@[category test, AMS 60]
theorem neighbors_card (v : ℤ × ℤ) : (neighbors v).card = 4 := by
  rcases v with ⟨x, y⟩
  have h1 : (x + 1, y) ≠ (x - 1, y) := by intro h; have := congrArg Prod.fst h; omega
  have h2 : (x + 1, y) ≠ (x, y + 1) := by intro h; have := congrArg Prod.fst h; omega
  have h3 : (x + 1, y) ≠ (x, y - 1) := by intro h; have := congrArg Prod.fst h; omega
  have h4 : (x - 1, y) ≠ (x, y + 1) := by intro h; have := congrArg Prod.fst h; omega
  have h5 : (x - 1, y) ≠ (x, y - 1) := by intro h; have := congrArg Prod.fst h; omega
  have h6 : (x, y + 1) ≠ (x, y - 1) := by intro h; have := congrArg Prod.snd h; omega
  simp [neighbors, h1, h2, h3, h4, h5, h6]

/-- For nonnegative reinforcement, every transition probability is nonnegative. -/
@[category test, AMS 60]
theorem stepProb_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (path : List (ℤ × ℤ)) (y : ℤ × ℤ) :
    0 ≤ stepProb δ path y := by
  dsimp [stepProb]
  split_ifs with hy
  · exact div_nonneg (edgeWeight_nonneg hδ _ _ _)
      (sum_edgeWeight_pos hδ _ _).le
  · exact le_rfl

/-- For nonnegative reinforcement, the transition probabilities from the current vertex sum to
$1$. -/
@[category test, AMS 60]
theorem stepProb_sum_one {δ : ℝ} (hδ : 0 ≤ δ) (path : List (ℤ × ℤ)) :
    ∑ y ∈ neighbors (currentVertex path), stepProb δ path y = 1 := by
  have hpos := sum_edgeWeight_pos hδ (traversedEdges path) (currentVertex path)
  have hsum :
      ∑ y ∈ neighbors (currentVertex path), stepProb δ path y =
        ∑ y ∈ neighbors (currentVertex path),
          edgeWeight δ (traversedEdges path) (currentVertex path) y /
            ∑ z ∈ neighbors (currentVertex path),
              edgeWeight δ (traversedEdges path) (currentVertex path) z := by
    refine Finset.sum_congr rfl ?_
    intro y hy
    simp [stepProb, hy]
  rw [hsum, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- At reinforcement $0$, once-reinforced random walk is simple random walk: each neighbour has
probability $1/4$. -/
@[category test, AMS 60]
theorem stepProb_zero_eq_quarter (path : List (ℤ × ℤ)) {y : ℤ × ℤ}
    (hy : y ∈ neighbors (currentVertex path)) :
    stepProb 0 path y = 1 / 4 := by
  have hweight : ∀ z, edgeWeight 0 (traversedEdges path) (currentVertex path) z = 1 := by
    intro z
    simp [edgeWeight]
  have hcard := neighbors_card (currentVertex path)
  simp [stepProb, hy, hweight, hcard]

/-- After the first step from the origin to $(1,0)$, the probability of stepping back to the origin
is $(1+\delta)/(4+\delta)$, which is strictly larger than $1/4$. -/
@[category test, AMS 60]
theorem stepProb_first_return {δ : ℝ} (hδ : 0 < δ) :
    stepProb δ [(0, 0), (1, 0)] (0, 0) = (1 + δ) / (4 + δ) ∧
      (1 : ℝ) / 4 < (1 + δ) / (4 + δ) := by
  have hcur : currentVertex [(0, 0), (1, 0)] = (1, 0) := by
    simp [currentVertex]
  have hmem : (0, 0) ∈ neighbors (1, 0) := by
    simp [neighbors]
  have htrav : traversedEdges [(0, 0), (1, 0)] = {s((0, 0), (1, 0))} := by
    simp [traversedEdges]
  have hback : edgeWeight δ (traversedEdges [(0, 0), (1, 0)]) (1, 0) (0, 0) = 1 + δ := by
    simp [edgeWeight, htrav, Sym2.eq_swap]
  have hother (z : ℤ × ℤ) (hz : z ∈ neighbors (1, 0)) (hne : z ≠ (0, 0)) :
      edgeWeight δ (traversedEdges [(0, 0), (1, 0)]) (1, 0) z = 1 := by
    have hne' : s((1, 0), z) ≠ s((0, 0), (1, 0)) := by
      intro heq
      have hz0 : z = (0, 0) := by
        simpa [Sym2.eq_iff] using heq
      exact hne hz0
    simp [edgeWeight, htrav, hne']
  have hsum :
      ∑ z ∈ neighbors (1, 0),
          edgeWeight δ (traversedEdges [(0, 0), (1, 0)]) (1, 0) z = 4 + δ := by
    have hcard := neighbors_card (1, 0)
    rw [← Finset.sum_erase_add _ _ hmem, hback]
    have herase :
        ∑ z ∈ (neighbors (1, 0)).erase (0, 0),
            edgeWeight δ (traversedEdges [(0, 0), (1, 0)]) (1, 0) z = 3 := by
      have hconst : ∀ z ∈ (neighbors (1, 0)).erase (0, 0),
          edgeWeight δ (traversedEdges [(0, 0), (1, 0)]) (1, 0) z = 1 := by
        intro z hz
        exact hother z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)
      rw [Finset.sum_congr rfl hconst]
      simp [Finset.card_erase_of_mem hmem, hcard]
    rw [herase]
    ring
  refine ⟨?_, ?_⟩
  · simp [stepProb, hcur, hmem, hback, hsum]
  · have hden : 0 < 4 + δ := by linarith
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hden]
    linarith

/-- **Sidoravicius's conjecture.** For every reinforcement parameter $\delta > 0$, once-reinforced
random walk on $\mathbb{Z}^2$ returns to the origin infinitely often, almost surely. -/
@[category research open, AMS 60]
theorem sidoravicius_orrw_z2_recurrence_conjecture (δ : ℝ) (hδ : 0 < δ)
    (μ : Measure (ℕ → ℤ × ℤ)) (hμ : IsOrrwLaw δ μ) :
    ∀ᵐ X ∂μ, Set.Infinite {n : ℕ | X n = (0, 0)} := by
  sorry

end OnceReinforcedRandomWalkZ2
