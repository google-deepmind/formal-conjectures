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
# Worst-Case Linear Extension Complexity of Convex $n$-Gons

The *linear extension complexity* $\mathrm{xc}(P)$ of a convex polytope $P \subset \mathbb{R}^d$
is the minimum number of facets of a convex polytope $Q$ (in any dimension) that projects linearly
onto $P$. By Yannakakis's theorem, $\mathrm{xc}(P)$ equals the nonnegative rank of the slack
matrix of $P$. For planar polygons, let
$$\mathrm{pc}(n) := \sup\bigl\{\mathrm{xc}(P) : P \subset \mathbb{R}^2 \text{ is a convex } n\text{-gon}\bigr\}.$$

Fiorini, Rothvoß, and Tiwary proved $\mathrm{pc}(n) \ge \sqrt{2n}$, which Padrol sharpened to
$\mathrm{pc}(n) \ge 2\sqrt{2n - 2} - 1$. On the upper-bound side, Shitov (2014) and Padrol–Pfeifle
(2015) first broke the trivial $n$-facet barrier with $\mathrm{pc}(n) \le \lceil 6n/7 \rceil$, and
Shitov (*Proc. Lond. Math. Soc.*, 2026) established $\mathrm{pc}(n) \le 147 n^{2/3}$. For
*cyclic* convex $n$-gons (whose vertices lie on a common circle), Kwan, Sauermann, and Zhao (2022)
proved $\mathrm{xc}(P) \le 24\sqrt{n}$. Whether $\mathrm{pc}(n) = \Theta(\sqrt{n})$ holds for all
convex $n$-gons (Padrol's conjecture) remains open.

*References:*

* M. Yannakakis, [Expressing combinatorial optimization problems by linear programs](https://doi.org/10.1016/0022-0000(91)90024-Y),
  J. Comput. System Sci. 43 (1991), no. 3, 441–466.
* S. Fiorini, T. Rothvoß, and H. R. Tiwary, [Extended formulations for polygons](https://doi.org/10.1007/s00454-012-9421-9),
  Discrete Comput. Geom. 48 (2012), no. 3, 658–668 (arXiv:1107.0371).
* Y. Shitov, [An upper bound for nonnegative rank](https://doi.org/10.1016/j.jcta.2013.10.004),
  J. Combin. Theory Ser. A 122 (2014), 126–132.
* A. Padrol and J. Pfeifle, [Polygons as sections of higher-dimensional polytopes](https://doi.org/10.37236/4315),
  Electron. J. Combin. 22 (2015), no. 1, Paper P1.24.
* A. Padrol, [Extension complexity of polytopes with few vertices or facets](https://doi.org/10.1137/16M1063721),
  SIAM J. Discrete Math. 30 (2016), no. 4, 2162–2176 (arXiv:1602.06894).
* M. Kwan, L. Sauermann, and Y. Zhao, [Extension complexity of low-dimensional polytopes](https://doi.org/10.1090/tran/8614),
  Trans. Amer. Math. Soc. 375 (2022), no. 6, 4209–4250 (arXiv:2006.08836).
* Y. Shitov, [Sublinear extensions of polygons](https://doi.org/10.1112/plms.70137),
  Proc. Lond. Math. Soc. 132 (2026), no. 4, e70137 (arXiv:1412.0728).
-/

@[expose] public section

open EuclideanGeometry
open scoped EuclideanGeometry Matrix

namespace PolygonExtensionComplexity

/-- A set $P \subseteq \mathbb{R}^2$ admits a *linear extended formulation* of size $m$ if there
exist $d, k \in \mathbb{N}$, matrices $A \in \mathbb{R}^{m \times d}$ and
$E \in \mathbb{R}^{k \times d}$, vectors $b \in \mathbb{R}^m$ and $c \in \mathbb{R}^k$, and a
linear map $\pi : \mathbb{R}^d \to \mathbb{R}^2$ such that the polyhedron
$Q = \{z \in \mathbb{R}^d : A z \le b,\; E z = c\}$ is nonempty, bounded, and satisfies
$\pi(Q) = P$. -/
def HasExtendedFormulation (P : Set ℝ²) (m : ℕ) : Prop :=
  ∃ (d k : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (E : Matrix (Fin k) (Fin d) ℝ) (c : Fin k → ℝ)
    (π : (Fin d → ℝ) →ₗ[ℝ] ℝ²),
    let Q : Set (Fin d → ℝ) := {z | A *ᵥ z ≤ b ∧ E *ᵥ z = c}
    Q.Nonempty ∧ Bornology.IsBounded Q ∧ π '' Q = P

/-- The *linear extension complexity* $\mathrm{xc}(P)$ of a polytope $P \subseteq \mathbb{R}^2$ is
the minimum number of linear inequalities defining a nonempty bounded polyhedron that projects
linearly onto $P$. -/
noncomputable def extensionComplexity (P : Set ℝ²) : ℕ :=
  sInf {m : ℕ | HasExtendedFormulation P m}

/-- If $P \subseteq \mathbb{R}^2$ admits a linear extended formulation of size $m$, then
$\mathrm{xc}(P) \le m$. -/
@[category API, AMS 52]
theorem extensionComplexity_le {P : Set ℝ²} {m : ℕ} (h : HasExtendedFormulation P m) :
    extensionComplexity P ≤ m :=
  Nat.sInf_le h

/-- Every nonempty finite set of $n$ points in $\mathbb{R}^2$ has a trivial simplex extended
formulation of size $n$ for its convex hull, witnessing nonemptiness of the set in
`extensionComplexity`. -/
@[category API, AMS 52]
theorem hasExtendedFormulation_convexHull_range {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ²) :
    HasExtendedFormulation (convexHull ℝ (Set.range p)) n := by
  refine ⟨n, 1, -1, 0, Matrix.of (fun _ _ ↦ (1 : ℝ)), fun _ ↦ 1,
    LinearMap.lsum ℝ (fun _ : Fin n ↦ ℝ) ℝ (fun i ↦ LinearMap.toSpanSingleton ℝ ℝ² (p i)),
    ?_, ?_, ?_⟩
  · refine ⟨Pi.single ⟨0, hn⟩ 1, ?_, ?_⟩
    · intro i
      simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply,
        neg_nonpos, Pi.single_apply]
      split_ifs <;> norm_num
    · ext r
      simp [Matrix.mulVec, dotProduct]
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun z hz ↦ ?_⟩
    have hnn : ∀ i, 0 ≤ z i := fun i ↦ by
      have hi := hz.1 i
      simpa [Matrix.neg_mulVec, Matrix.one_mulVec] using hi
    have hsum : ∑ i, z i = 1 := by
      have h0 := congr_fun hz.2 0
      simpa [Matrix.mulVec, dotProduct] using h0
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn i), ← hsum]
    exact Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
  · ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, convexHull_range_eq_exists_affineCombination]
    constructor
    · rintro ⟨z, ⟨hA, hE⟩, rfl⟩
      have hsum : ∑ i, z i = 1 := by
        have h0 := congr_fun hE 0
        simpa [Matrix.mulVec, dotProduct] using h0
      refine ⟨Finset.univ, z, fun i _ ↦ ?_, hsum, ?_⟩
      · have hi := hA i
        simpa [Matrix.neg_mulVec, Matrix.one_mulVec] using hi
      · rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
        simp [LinearMap.lsum]
    · rintro ⟨s, w, hw, hsum, rfl⟩
      classical
      let z : Fin n → ℝ := fun i ↦ if i ∈ s then w i else 0
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · intro i
        simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply, neg_nonpos, z]
        split_ifs with hi
        · exact hw i hi
        · exact le_rfl
      · ext r
        simp [Matrix.mulVec, dotProduct, z, Finset.sum_ite_mem, hsum]
      · rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
        simp [LinearMap.lsum, z, Finset.sum_ite_mem]

/-- There exists an absolute constant $C > 0$ such that every convex $n$-gon $P \subset \mathbb{R}^2$
($n \ge 3$) has linear extension complexity $\mathrm{xc}(P) \le C \sqrt{n \log n}$. -/
@[category research open, AMS 52]
theorem polygon_extension_complexity_sqrt_log :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n → ℝ²),
      IsConvexPolygon p →
      (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤
        C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  sorry

/-- Padrol's conjecture on worst-case polygon extension complexity: there exists an absolute
constant $C > 0$ such that every convex $n$-gon $P \subset \mathbb{R}^2$ ($n \ge 3$) has linear
extension complexity $\mathrm{xc}(P) \le C \sqrt{n}$. -/
@[category research open, AMS 52]
theorem polygon_extension_complexity_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n → ℝ²),
      IsConvexPolygon p →
      (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤
        C * Real.sqrt (n : ℝ) := by
  sorry

/-- There exists an absolute constant $C > 0$ such that every cyclic convex $n$-gon
$P \subset \mathbb{R}^2$ ($n \ge 3$) — that is, a convex $n$-gon whose vertices lie on a common
circle — has linear extension complexity $\mathrm{xc}(P) \le C \sqrt{n}$. -/
@[category research open, AMS 52]
theorem polygon_extension_complexity_cyclic_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin n → ℝ²),
      IsConvexPolygon p → Cospherical (Set.range p) →
      (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤
        C * Real.sqrt (n : ℝ) := by
  sorry

end PolygonExtensionComplexity
