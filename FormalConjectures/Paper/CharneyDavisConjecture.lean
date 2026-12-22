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
# The Charney–Davis conjecture

A finite simplicial complex $\Delta$ is **flag** if it is the clique complex $\operatorname{Cl}(G)$
of a finite simple graph $G$ (its minimal non-faces have size $2$). For a $(2d - 1)$-dimensional
flag simplicial complex $\Delta$ with $f$-vector $(f_{-1}, f_0, \dots, f_{2d-1})$, where
$f_{k-1}$ is the number of $k$-cliques of $G$, the $h$-polynomial is
$$h(\Delta, t) = \sum_{k=0}^{2d} f_{k-1} (t - 1)^{2d - k}.$$
In particular, its value at $t = -1$ is
$$h(\Delta, -1) = \sum_{k=0}^{2d} (-2)^{2d - k} f_{k-1}.$$

In 1995, Charney and Davis [CD95] conjectured that for every flag triangulation of the
$(2d - 1)$-dimensional sphere $S^{2d-1}$ (more generally, every flag generalized homology
$(2d - 1)$-sphere),
$$(-1)^d h(\Delta, -1) \ge 0.$$
This is a combinatorial analogue of the Hopf conjecture on the sign of the Euler characteristic of
even-dimensional nonpositively curved manifolds.

The case $d = 1$ ($S^1$) is elementary (a flag triangulation of $S^1$ is a cycle of length
$m \ge 4$, giving $(-1)^1 h(\Delta, -1) = m - 4 \ge 0$), and the case $d = 2$ ($S^3$) was proved
by Davis and Okun [DO01] using $\ell^2$-Betti numbers. The conjecture remains open for all
$d \ge 3$ (dimension $2d - 1 \ge 5$).

*References:*
* [CD95] R. Charney and M. Davis, *The Euler characteristic of a nonpositively curved, piecewise
  Euclidean manifold*, Pacific J. Math. 171 (1995), no. 1, 117–137.
  [doi:10.2140/pjm.1995.171.117](https://doi.org/10.2140/pjm.1995.171.117)
* [DO01] M. W. Davis and B. Okun, *Vanishing theorems and conjectures for the $\ell^2$-homology of
  right-angled Coxeter groups*, Geom. Topol. 5 (2001), 7–74.
  [doi:10.2140/gt.2001.5.7](https://doi.org/10.2140/gt.2001.5.7)
* [Ga05] Ś. R. Gal, *Real root conjecture fails for five- and higher-dimensional spheres*,
  Discrete Comput. Geom. 34 (2005), no. 2, 269–284.
  [doi:10.1007/s00454-005-1171-5](https://doi.org/10.1007/s00454-005-1171-5)
-/

@[expose] public section

open SimpleGraph

namespace CharneyDavisConjecture

/--
The **geometric realization** $|\operatorname{Cl}(G)| \subseteq \mathbb{R}^V$ of the clique complex
(flag complex) of a finite simple graph $G$, consisting of convex combinations of vertices whose
support forms a clique in $G$.
-/
def CliqueComplexRealization {V : Type*} [Fintype V] (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ G.IsClique {v | 0 < x v}}

/--
The value $h(\operatorname{Cl}(G), -1) = \sum_{k=0}^{n} (-2)^{n - k} f_{k-1}$ of the
$h$-polynomial of the clique complex of $G$ at $t = -1$ (for an $(n - 1)$-dimensional complex),
where $f_{k-1}$ is the number of $k$-cliques of $G$.
-/
def hEvalNegOne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-2 : ℤ) ^ (n - k) * ((G.cliqueFinset k).card : ℤ)

/--
**The Charney–Davis conjecture (1995).**

For every $d \ge 1$ and every finite simple graph $G$ whose clique complex is a triangulation of
the $(2d - 1)$-dimensional sphere $S^{2d-1}$,
$$(-1)^d h(\operatorname{Cl}(G), -1) \ge 0.$$
-/
@[category research open, AMS 5 52 57]
theorem charney_davis_conjecture
    (d : ℕ) (hd : 1 ≤ d)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsphere : Nonempty (CliqueComplexRealization G ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * d))) 1)) :
    0 ≤ (-1 : ℤ) ^ d * hEvalNegOne G (2 * d) := by
  sorry

/--
**The Charney–Davis conjecture (1995), strictly open dimensions ($d \ge 3$, i.e. $S^{2d-1}$ of
dimension $\ge 5$).**

The cases $d = 1$ ($S^1$) and $d = 2$ ($S^3$, Davis–Okun [DO01]) are proved; $d \ge 3$ remains open.
-/
@[category research open, AMS 5 52 57]
theorem charney_davis_conjecture.variants.dim_ge_five
    (d : ℕ) (hd : 3 ≤ d)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsphere : Nonempty (CliqueComplexRealization G ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * d))) 1)) :
    0 ≤ (-1 : ℤ) ^ d * hEvalNegOne G (2 * d) := by
  sorry

/-! ### Sanity checks -/

/--
The $1$-skeleton of the boundary of the $n$-dimensional cross-polytope (the complete multipartite
graph $K_{2, 2, \dots, 2}$ on $2n$ vertices): two vertices $(i, b_1)$ and $(j, b_2)$ are adjacent
if and only if $i \ne j$.
-/
def crossPolytopeGraph (n : ℕ) : SimpleGraph (Fin n × Bool) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (n : ℕ) : DecidableRel (crossPolytopeGraph n).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 ≠ v.1))

/-- Every vertex of $G$ gives a point in its clique complex realization. -/
@[category API, AMS 5 57]
theorem cliqueComplexRealization_nonempty {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : (CliqueComplexRealization G).Nonempty := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨Pi.single v₀ (1 : ℝ), ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v = v₀
    · simp [hv]
    · simp [Pi.single_eq_of_ne hv]
  · simp
  · intro a ha b hb hab
    exfalso
    have ha' : a = v₀ := by
      by_contra h
      simp [Pi.single_eq_of_ne h] at ha
    have hb' : b = v₀ := by
      by_contra h
      simp [Pi.single_eq_of_ne h] at hb
    exact hab (ha'.trans hb'.symm)

/--
The number of $k$-cliques of the $n$-dimensional cross-polytope graph is $\binom{n}{k} 2^k$.
-/
@[category API, AMS 5]
theorem card_cliqueFinset_crossPolytopeGraph (n k : ℕ) :
    ((crossPolytopeGraph n).cliqueFinset k).card = n.choose k * 2 ^ k := by
  let S : Finset (Σ s : {s : Finset (Fin n) // s.card = k}, (s.1 → Bool)) := Finset.univ
  have hS_card : S.card = n.choose k * 2 ^ k := by
    rw [Finset.card_univ, Fintype.card_sigma]
    have hsum : ∀ x : {s : Finset (Fin n) // s.card = k}, Fintype.card (x.1 → Bool) = 2 ^ k := by
      intro ⟨s, hs⟩
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hs]
    simp_rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun s : Finset (Fin n) => s.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext s
      simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hS_card]
  symm
  refine Finset.card_bij
    (fun (x : Σ s : {s : Finset (Fin n) // s.card = k}, (s.1 → Bool)) _ =>
      x.1.1.attach.image fun i => (i.1, x.2 i))
    ?_ ?_ ?_
  · rintro ⟨⟨s, hs⟩, f⟩ -
    rw [mem_cliqueFinset_iff]
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨ia, -, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨ib, -, rfl⟩
      intro hfst
      apply hab
      have hia : ia = ib := Subtype.ext hfst
      subst hia
      rfl
    · rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, hs]
      · intro a b h
        exact Subtype.ext (congrArg Prod.fst h)
  · rintro ⟨⟨s₁, hs₁⟩, f₁⟩ - ⟨⟨s₂, hs₂⟩, f₂⟩ - hEq
    have hsEq : s₁ = s₂ := by
      ext i
      constructor
      · intro hi
        have hmem : (i, f₁ ⟨i, hi⟩) ∈ s₂.attach.image fun j => (j.1, f₂ j) := by
          rw [← hEq]
          exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
        have hji : j.1 = i := congrArg Prod.fst hj
        exact hji ▸ j.2
      · intro hi
        have hmem : (i, f₂ ⟨i, hi⟩) ∈ s₁.attach.image fun j => (j.1, f₁ j) := by
          rw [hEq]
          exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
        have hji : j.1 = i := congrArg Prod.fst hj
        exact hji ▸ j.2
    subst hsEq
    congr 1
    funext ⟨i, hi⟩
    have hmem : (i, f₁ ⟨i, hi⟩) ∈ s₁.attach.image fun j => (j.1, f₂ j) := by
      rw [← hEq]
      exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
    have hji : j = ⟨i, hi⟩ := Subtype.ext (congrArg Prod.fst hj)
    subst hji
    exact (congrArg Prod.snd hj).symm
  · intro C hC
    rw [mem_cliqueFinset_iff] at hC
    have hinj : Set.InjOn Prod.fst (C : Set (Fin n × Bool)) := by
      intro a ha b hb hab
      by_contra hne
      exact hC.1 ha hb hne hab
    let s : Finset (Fin n) := C.image Prod.fst
    have hs : s.card = k := by
      rw [Finset.card_image_of_injOn hinj, hC.2]
    let f : s → Bool := fun i => decide ((i.1, true) ∈ C)
    refine ⟨⟨⟨s, hs⟩, f⟩, Finset.mem_univ _, ?_⟩
    ext ⟨i, b⟩
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨j, hj, hpair⟩
      have hji : j = i := congrArg Prod.fst hpair
      subst hji
      have hb : f ⟨j, hj⟩ = b := congrArg Prod.snd hpair
      subst hb
      rcases Finset.mem_image.mp hj with ⟨⟨j', b'⟩, hmem, hfst⟩
      dsimp only at hfst
      subst hfst
      cases b'
      · by_cases ht : (j', true) ∈ C
        · exfalso
          exact hC.1 hmem ht (by simp) rfl
        · simp [f, ht, hmem]
      · simp [f, hmem]
    · intro hmem
      have hi : i ∈ s := Finset.mem_image.mpr ⟨(i, b), hmem, rfl⟩
      refine ⟨i, hi, Prod.ext rfl ?_⟩
      cases b
      · by_cases ht : (i, true) ∈ C
        · exfalso
          exact hC.1 hmem ht (by simp) rfl
        · simp [f, ht]
      · simp [f, hmem]

/--
The boundary of the $2d$-dimensional cross-polytope achieves exact equality
$h(\partial \beta_{2d}, -1) = 0$ in the Charney–Davis conjecture for every $d \ge 1$.
-/
@[category test, AMS 5 52]
theorem hEvalNegOne_crossPolytope (d : ℕ) (hd : 1 ≤ d) :
    hEvalNegOne (crossPolytopeGraph (2 * d)) (2 * d) = 0 := by
  unfold hEvalNegOne
  simp_rw [card_cliqueFinset_crossPolytopeGraph, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hbinom :
      ∑ k ∈ Finset.range (2 * d + 1),
        (2 : ℤ) ^ k * (-2 : ℤ) ^ (2 * d - k) * ((2 * d).choose k : ℤ) =
      ((2 : ℤ) + (-2 : ℤ)) ^ (2 * d) :=
    (add_pow (2 : ℤ) (-2 : ℤ) (2 * d)).symm
  have hEq :
      (∑ k ∈ Finset.range (2 * d + 1),
        (-2 : ℤ) ^ (2 * d - k) * (((2 * d).choose k : ℤ) * (2 : ℤ) ^ k)) =
      ∑ k ∈ Finset.range (2 * d + 1),
        (2 : ℤ) ^ k * (-2 : ℤ) ^ (2 * d - k) * ((2 * d).choose k : ℤ) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [hEq, hbinom, add_neg_cancel, zero_pow (by omega)]

/--
The $5$-cycle $C_5$ is a flag triangulation of $S^1$ ($d = 1$) satisfying the Charney–Davis
inequality strictly: $(-1)^1 h(C_5, -1) = 1 > 0$.
-/
@[category test, AMS 5]
theorem hEvalNegOne_cycle5 :
    let C5 : SimpleGraph (Fin 5) :=
      { Adj := fun i j => j - i = 1 ∨ i - j = 1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun i h => by rcases h with h | h <;> simp at h⟩ }
    haveI : DecidableRel C5.Adj := fun i j => inferInstanceAs (Decidable (j - i = 1 ∨ i - j = 1))
    (-1 : ℤ) ^ 1 * hEvalNegOne C5 2 = 1 := by
  decide

end CharneyDavisConjecture
