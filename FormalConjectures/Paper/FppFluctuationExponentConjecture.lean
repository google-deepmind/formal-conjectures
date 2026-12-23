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
# The KPZ fluctuation exponent for first-passage percolation on $\mathbb{Z}^2$

First-passage percolation assigns i.i.d. nonnegative weights to the edges of a lattice and studies
the induced random metric. On the nearest-neighbour graph of $\mathbb{Z}^2$, the first-passage time
$T(u,v)$ is the infimum of the total weight of a walk from $u$ to $v$. Hammersley and Welsh
introduced the model in 1965. The subadditive ergodic theorem gives linear growth of
$T((0,0),(n,0))$. The open problem is the size of the fluctuations about that mean.

Physicists predict that the fluctuations lie in the Kardar–Parisi–Zhang universality class. In
two dimensions the predicted fluctuation exponent is $\chi = 1/3$, so
$$\operatorname{Var} T((0,0),(n,0)) = n^{2/3+o(1)}.$$
Auffinger, Damron and Hanson record this prediction in Section 3.1 of their survey and ask, in
Question 13, for a proof that $\chi = 1/3$ when $d = 2$. The meaning of the asymptotic is not
unique. The statement below uses the logarithmic form
$$\lim_{n\to\infty} \frac{\log \operatorname{Var} T((0,0),(n,0))}{\log n} = \frac{2}{3}.$$

The edge weights are i.i.d. exponential random variables of rate $1$. This law is continuous, so a
minimizing walk exists almost surely, and it satisfies the moment hypotheses of the known variance
bounds.

## Known bounds
- Kesten proved $\operatorname{Var} T((0,0),(n,0)) = O(n)$.
- Newman and Piza, and for exponential weights Pemantle and Peres, proved a lower bound of order
  $\log n$.
- Benjamini, Kalai and Schramm, and later Benaïm and Rossignol, proved
  $\operatorname{Var} T((0,0),(n,0)) = O(n/\log n)$ for a class of laws that includes the
  exponential. Damron, Hanson and Sosoe extended the sublinear bound.
- The same $2/3$ exponent is known in directed last-passage models that are believed to share the
  KPZ class. For undirected first-passage percolation the exponent remains open, including the
  weaker claim $\chi < 1/2$.

*References:*
- [HW65] Hammersley, J. M. and Welsh, D. J. A., *First-passage percolation, subadditive processes,
  stochastic networks, and generalized renewal theory*, Bernoulli–Bayes–Laplace Anniversary Volume,
  Springer, 1965, 61–110.
- [Kes93] Kesten, H., *On the speed of convergence in first-passage percolation*, Ann. Appl. Probab.
  3 (1993), 296–338.
- [NP95] Newman, C. M. and Piza, M. S. T., *Divergence of shape fluctuations in two dimensions*,
  Ann. Probab. 23 (1995), 977–1005.
- [BKS03] Benjamini, I., Kalai, G. and Schramm, O., *First passage percolation has sublinear
  distance variance*, Ann. Probab. 31 (2003), 1970–1978.
- [ADH17] Auffinger, A., Damron, M. and Hanson, J., *50 years of first-passage percolation*,
  University Lecture Series 68, Amer. Math. Soc., 2017. arXiv:1511.03262.
- [DHS15] Damron, M., Hanson, J. and Sosoe, P., *Sublinear variance in first-passage percolation
  for general distributions*, Probab. Theory Related Fields 163 (2015), 223–258.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace FppFluctuationExponent

/-- Adjacency of the nearest-neighbour square lattice: the $\ell^1$ distance is $1$. -/
def z2Adj (u v : ℤ × ℤ) : Prop :=
  Int.natAbs (u.1 - v.1) + Int.natAbs (u.2 - v.2) = 1

/-- The nearest-neighbour square lattice. Vertices $u$ and $v$ are adjacent when their
$\ell^1$ distance is $1$. -/
def Z2Graph : SimpleGraph (ℤ × ℤ) where
  Adj := z2Adj
  symm := ⟨fun u v h => by
    dsimp [z2Adj] at h ⊢
    omega⟩
  loopless := ⟨fun u h => by
    dsimp [z2Adj] at h
    omega⟩

/-- An edge-weight configuration on the square lattice. -/
abbrev Config := Z2Graph.edgeSet → ℝ

/-- The $\ell^1$ distance on $\mathbb{Z}^2$. -/
def latticeDist (u v : ℤ × ℤ) : ℕ :=
  Int.natAbs (u.1 - v.1) + Int.natAbs (u.2 - v.2)

/-- The weight of an unordered pair, and $0$ if the pair is not a lattice edge. -/
noncomputable def edgeWeight (ω : Config) (e : Sym2 (ℤ × ℤ)) : ℝ :=
  open scoped Classical in
  if h : e ∈ Z2Graph.edgeSet then ω ⟨e, h⟩ else 0

/-- The total weight of the edges of a walk. -/
noncomputable def walkWeight (ω : Config) {u v : ℤ × ℤ} (p : Z2Graph.Walk u v) : ℝ :=
  (p.edges.map (edgeWeight ω)).sum

/-- The first-passage time from $u$ to $v$: the infimum of the weights of walks from $u$ to $v$. -/
noncomputable def passageTime (ω : Config) (u v : ℤ × ℤ) : ℝ :=
  sInf (Set.range fun p : Z2Graph.Walk u v => walkWeight ω p)

instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

/-- The law of i.i.d. rate-$1$ exponential edge weights. -/
noncomputable def expOneProductMeasure : Measure Config :=
  Measure.infinitePi fun _ : Z2Graph.edgeSet => expMeasure 1

/-- The variance of the axial first-passage time $T((0,0),(n,0))$. -/
noncomputable def axialVariance (n : ℕ) : ℝ :=
  variance (fun ω : Config => passageTime ω (0, 0) (n, 0)) expOneProductMeasure

@[category API, AMS 60]
lemma latticeDist_self (u : ℤ × ℤ) : latticeDist u u = 0 := by
  simp [latticeDist]

@[category API, AMS 60]
lemma latticeDist_eq_adj (u v : ℤ × ℤ) : Z2Graph.Adj u v ↔ latticeDist u v = 1 := by
  rfl

@[category API, AMS 60]
lemma latticeDist_triangle (u v w : ℤ × ℤ) :
    latticeDist u w ≤ latticeDist u v + latticeDist v w := by
  have h1 : Int.natAbs (u.1 - w.1) ≤ Int.natAbs (u.1 - v.1) + Int.natAbs (v.1 - w.1) := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      Int.natAbs_add_le (u.1 - v.1) (v.1 - w.1)
  have h2 : Int.natAbs (u.2 - w.2) ≤ Int.natAbs (u.2 - v.2) + Int.natAbs (v.2 - w.2) := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      Int.natAbs_add_le (u.2 - v.2) (v.2 - w.2)
  dsimp [latticeDist]
  omega

@[category API, AMS 60]
lemma latticeDist_le_length {u v : ℤ × ℤ} (p : Z2Graph.Walk u v) :
    latticeDist u v ≤ p.length := by
  induction p with
  | nil => simp [latticeDist_self]
  | @cons u v w h p ih =>
    have hadj : latticeDist u v = 1 := h
    have htri := latticeDist_triangle u v w
    simp [SimpleGraph.Walk.length_cons]
    omega

@[category API, AMS 60]
lemma adj_step_right (x y : ℤ) : Z2Graph.Adj (x, y) (x + 1, y) := by
  change z2Adj (x, y) (x + 1, y)
  dsimp [z2Adj]
  omega

@[category API, AMS 60]
lemma adj_step_left (x y : ℤ) : Z2Graph.Adj (x, y) (x - 1, y) := by
  change z2Adj (x, y) (x - 1, y)
  dsimp [z2Adj]
  omega

@[category API, AMS 60]
lemma adj_step_up (x y : ℤ) : Z2Graph.Adj (x, y) (x, y + 1) := by
  change z2Adj (x, y) (x, y + 1)
  dsimp [z2Adj]
  omega

@[category API, AMS 60]
lemma adj_step_down (x y : ℤ) : Z2Graph.Adj (x, y) (x, y - 1) := by
  change z2Adj (x, y) (x, y - 1)
  dsimp [z2Adj]
  omega

@[category API, AMS 60]
lemma latticeDist_step_right {x y : ℤ} {v : ℤ × ℤ} (h : x < v.1) :
    latticeDist (x + 1, y) v + 1 = latticeDist (x, y) v := by
  dsimp [latticeDist]
  omega

@[category API, AMS 60]
lemma latticeDist_step_left {x y : ℤ} {v : ℤ × ℤ} (h : v.1 < x) :
    latticeDist (x - 1, y) v + 1 = latticeDist (x, y) v := by
  dsimp [latticeDist]
  omega

@[category API, AMS 60]
lemma latticeDist_step_up {x y : ℤ} {v : ℤ × ℤ} (_hx : x = v.1) (h : y < v.2) :
    latticeDist (x, y + 1) v + 1 = latticeDist (x, y) v := by
  dsimp [latticeDist]
  omega

@[category API, AMS 60]
lemma latticeDist_step_down {x y : ℤ} {v : ℤ × ℤ} (_hx : x = v.1) (h : v.2 < y) :
    latticeDist (x, y - 1) v + 1 = latticeDist (x, y) v := by
  dsimp [latticeDist]
  omega

@[category API, AMS 60]
lemma latticeDist_pos_of_ne {u v : ℤ × ℤ} (h : u ≠ v) : 0 < latticeDist u v := by
  have hcoord : u.1 ≠ v.1 ∨ u.2 ≠ v.2 := by
    contrapose! h
    exact Prod.ext h.1 h.2
  dsimp [latticeDist]
  omega

@[category API, AMS 60]
lemma exists_step_toward {u v : ℤ × ℤ} (h : u ≠ v) :
    ∃ w, Z2Graph.Adj u w ∧ latticeDist w v + 1 = latticeDist u v := by
  by_cases hx : u.1 < v.1
  · refine ⟨(u.1 + 1, u.2), adj_step_right u.1 u.2, ?_⟩
    simpa using latticeDist_step_right (x := u.1) (y := u.2) (v := v) hx
  · by_cases hx' : v.1 < u.1
    · refine ⟨(u.1 - 1, u.2), adj_step_left u.1 u.2, ?_⟩
      simpa using latticeDist_step_left (x := u.1) (y := u.2) (v := v) hx'
    · have hxeq : u.1 = v.1 := le_antisymm (le_of_not_gt hx') (le_of_not_gt hx)
      by_cases hy : u.2 < v.2
      · refine ⟨(u.1, u.2 + 1), adj_step_up u.1 u.2, ?_⟩
        simpa using latticeDist_step_up (x := u.1) (y := u.2) (v := v) hxeq hy
      · have hy2 : v.2 < u.2 := by
          have : u.2 ≠ v.2 := fun hyeq => h (Prod.ext hxeq hyeq)
          omega
        refine ⟨(u.1, u.2 - 1), adj_step_down u.1 u.2, ?_⟩
        simpa using latticeDist_step_down (x := u.1) (y := u.2) (v := v) hxeq hy2

/-- There is a walk from $u$ to $v$ whose length equals the $\ell^1$ distance. -/
@[category API, AMS 60]
lemma exists_walk_length_latticeDist (u v : ℤ × ℤ) :
    ∃ p : Z2Graph.Walk u v, p.length = latticeDist u v := by
  generalize hn : latticeDist u v = n
  induction n using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    by_cases huv : u = v
    · subst huv
      refine ⟨SimpleGraph.Walk.nil, ?_⟩
      simp [latticeDist_self] at hn
      rw [SimpleGraph.Walk.length_nil]
      exact hn
    · obtain ⟨w, hadj, hstep⟩ := exists_step_toward huv
      have hw : latticeDist w v < n := by omega
      obtain ⟨p, hp⟩ := ih (latticeDist w v) hw w v rfl
      refine ⟨SimpleGraph.Walk.cons hadj p, ?_⟩
      simp [SimpleGraph.Walk.length_cons, hp]
      omega

noncomputable def latticeWalk (u v : ℤ × ℤ) : Z2Graph.Walk u v :=
  (exists_walk_length_latticeDist u v).choose

instance (u v : ℤ × ℤ) : Nonempty (Z2Graph.Walk u v) :=
  ⟨latticeWalk u v⟩

@[category API, AMS 60]
lemma latticeWalk_length (u v : ℤ × ℤ) : (latticeWalk u v).length = latticeDist u v :=
  (exists_walk_length_latticeDist u v).choose_spec

@[category API, AMS 60]
lemma edgeWeight_of_mem (ω : Config) {e : Sym2 (ℤ × ℤ)} (he : e ∈ Z2Graph.edgeSet) :
    edgeWeight ω e = ω ⟨e, he⟩ := by
  simp [edgeWeight, he]

@[category API, AMS 60]
lemma walkWeight_nonneg {ω : Config} (hω : ∀ e, 0 ≤ ω e) {u v : ℤ × ℤ}
    (p : Z2Graph.Walk u v) : 0 ≤ walkWeight ω p := by
  refine List.sum_nonneg ?_
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have he' : e ∈ Z2Graph.edgeSet := p.edges_subset_edgeSet he
  simpa [edgeWeight_of_mem ω he'] using hω ⟨e, he'⟩

@[category API, AMS 60]
lemma walkWeight_nil (ω : Config) (u : ℤ × ℤ) :
    walkWeight ω (SimpleGraph.Walk.nil : Z2Graph.Walk u u) = 0 := by
  simp [walkWeight, SimpleGraph.Walk.edges_nil]

@[category API, AMS 60]
lemma walkWeight_append (ω : Config) {u v w : ℤ × ℤ}
    (p : Z2Graph.Walk u v) (q : Z2Graph.Walk v w) :
    walkWeight ω (p.append q) = walkWeight ω p + walkWeight ω q := by
  simp [walkWeight, SimpleGraph.Walk.edges_append, List.map_append, List.sum_append]

@[category API, AMS 60]
lemma walkWeight_reverse (ω : Config) {u v : ℤ × ℤ} (p : Z2Graph.Walk u v) :
    walkWeight ω p.reverse = walkWeight ω p := by
  simp [walkWeight, SimpleGraph.Walk.edges_reverse, List.map_reverse, List.sum_reverse]

@[category API, AMS 60]
lemma walkWeightSet_nonempty (ω : Config) (u v : ℤ × ℤ) :
    (Set.range fun p : Z2Graph.Walk u v => walkWeight ω p).Nonempty :=
  ⟨walkWeight ω (latticeWalk u v), ⟨latticeWalk u v, rfl⟩⟩

@[category API, AMS 60]
lemma walkWeightSet_bddBelow {ω : Config} (hω : ∀ e, 0 ≤ ω e) (u v : ℤ × ℤ) :
    BddBelow (Set.range fun p : Z2Graph.Walk u v => walkWeight ω p) :=
  ⟨0, fun _ ⟨p, hp⟩ => hp ▸ walkWeight_nonneg hω p⟩

@[category API, AMS 60]
lemma passageTime_le_walkWeight {ω : Config} (hω : ∀ e, 0 ≤ ω e) {u v : ℤ × ℤ}
    (p : Z2Graph.Walk u v) : passageTime ω u v ≤ walkWeight ω p :=
  csInf_le (walkWeightSet_bddBelow hω u v) ⟨p, rfl⟩

@[category API, AMS 60]
lemma exists_walkWeight_lt {ω : Config} (_hω : ∀ e, 0 ≤ ω e) (u v : ℤ × ℤ) {b : ℝ}
    (hb : passageTime ω u v < b) :
    ∃ p : Z2Graph.Walk u v, walkWeight ω p < b := by
  obtain ⟨_, ⟨p, rfl⟩, hw⟩ :=
    exists_lt_of_csInf_lt (walkWeightSet_nonempty ω u v) hb
  exact ⟨p, hw⟩

/-- The constant configuration with every edge weight equal to $1$. -/
def unitConfig : Config := fun _ => 1

@[category API, AMS 60]
lemma unitConfig_nonneg : ∀ e, 0 ≤ unitConfig e := fun _ => zero_le_one

@[category API, AMS 60]
lemma edgeWeight_unit {e : Sym2 (ℤ × ℤ)} (he : e ∈ Z2Graph.edgeSet) :
    edgeWeight unitConfig e = 1 := by
  simp [edgeWeight_of_mem unitConfig he, unitConfig]

@[category API, AMS 60]
lemma walkWeight_unit {u v : ℤ × ℤ} (p : Z2Graph.Walk u v) :
    walkWeight unitConfig p = p.length := by
  induction p with
  | nil => simp [walkWeight_nil]
  | @cons u v w h p ih =>
    have he : s(u, v) ∈ Z2Graph.edgeSet := h
    simp [walkWeight, SimpleGraph.Walk.edges_cons, edgeWeight_unit he,
      SimpleGraph.Walk.length_cons] at ih ⊢
    rw [ih]
    ring

@[category API, AMS 60]
lemma latticeDist_origin_axis (n : ℕ) : latticeDist (0, 0) ((n : ℤ), 0) = n := by
  simp [latticeDist]

/-- Nonnegative weights make the first-passage time from a vertex to itself equal to $0$. -/
@[category test, AMS 60]
theorem passageTime_self {ω : Config} (hω : ∀ e, 0 ≤ ω e) (u : ℤ × ℤ) :
    passageTime ω u u = 0 := by
  refine le_antisymm ?_ ?_
  · simpa [walkWeight_nil] using
      passageTime_le_walkWeight hω (SimpleGraph.Walk.nil : Z2Graph.Walk u u)
  · exact le_csInf (walkWeightSet_nonempty ω u u) fun _ ⟨p, hp⟩ =>
      hp ▸ walkWeight_nonneg hω p

/-- Nonnegative weights make every first-passage time nonnegative. -/
@[category test, AMS 60]
theorem passageTime_nonneg {ω : Config} (hω : ∀ e, 0 ≤ ω e) (u v : ℤ × ℤ) :
    0 ≤ passageTime ω u v :=
  le_csInf (walkWeightSet_nonempty ω u v) fun _ ⟨p, hp⟩ => hp ▸ walkWeight_nonneg hω p

/-- First-passage time is symmetric, because the lattice is undirected. -/
@[category test, AMS 60]
theorem passageTime_symm (ω : Config) (u v : ℤ × ℤ) :
    passageTime ω u v = passageTime ω v u := by
  have hrange :
      Set.range (fun p : Z2Graph.Walk u v => walkWeight ω p) =
        Set.range (fun p : Z2Graph.Walk v u => walkWeight ω p) := by
    ext w
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.reverse, walkWeight_reverse ω p⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.reverse, walkWeight_reverse ω p⟩
  simp [passageTime, hrange]

/-- Nonnegative weights make first-passage time satisfy the triangle inequality. -/
@[category test, AMS 60]
theorem passageTime_triangle {ω : Config} (hω : ∀ e, 0 ≤ ω e) (u v w : ℤ × ℤ) :
    passageTime ω u w ≤ passageTime ω u v + passageTime ω v w := by
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨p, hp⟩ := exists_walkWeight_lt hω u v (lt_add_of_pos_right _ hε2)
  obtain ⟨q, hq⟩ := exists_walkWeight_lt hω v w (lt_add_of_pos_right _ hε2)
  have hle := passageTime_le_walkWeight hω (p.append q)
  rw [walkWeight_append] at hle
  linarith

/-- For unit weights, the first-passage time from $(0,0)$ to $(n,0)$ equals $n$. -/
@[category test, AMS 60]
theorem passageTime_const_one (n : ℕ) :
    passageTime unitConfig (0, 0) ((n : ℤ), 0) = n := by
  have hmem : (n : ℝ) ∈ Set.range fun p : Z2Graph.Walk (0, 0) ((n : ℤ), 0) =>
      walkWeight unitConfig p := by
    refine ⟨latticeWalk (0, 0) ((n : ℤ), 0), ?_⟩
    simp [walkWeight_unit, latticeWalk_length, latticeDist_origin_axis]
  have hlb : ∀ w ∈ Set.range fun p : Z2Graph.Walk (0, 0) ((n : ℤ), 0) =>
      walkWeight unitConfig p, (n : ℝ) ≤ w := by
    rintro _ ⟨p, rfl⟩
    have hlen := latticeDist_le_length p
    simpa [walkWeight_unit, latticeDist_origin_axis] using (Nat.cast_le (α := ℝ)).2 hlen
  exact le_antisymm
    (csInf_le (walkWeightSet_bddBelow unitConfig_nonneg _ _) hmem)
    (le_csInf (walkWeightSet_nonempty unitConfig _ _) hlb)

/-- The product of the rate-$1$ exponential laws is a probability measure. -/
@[category test, AMS 60]
theorem expOneProductMeasure_isProbabilityMeasure :
    IsProbabilityMeasure expOneProductMeasure := by
  dsimp [expOneProductMeasure]
  infer_instance

/-- **KPZ fluctuation exponent for first-passage percolation on $\mathbb{Z}^2$.**
Equip the edges of the nearest-neighbour lattice with i.i.d. exponential weights of rate $1$.
Then the variance of the first-passage time from $(0,0)$ to $(n,0)$ satisfies
$$\lim_{n\to\infty} \frac{\log \operatorname{Var} T((0,0),(n,0))}{\log n} = \frac{2}{3}.$$
This is the prediction $\chi = 1/3$ recorded in [ADH17, Section 3.1, Question 13]. -/
@[category research open, AMS 60]
theorem fpp_fluctuation_exponent_conjecture :
    Tendsto (fun n : ℕ => Real.log (axialVariance n) / Real.log n) atTop (𝓝 (2 / 3)) := by
  sorry

end FppFluctuationExponent
