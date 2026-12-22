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
# The Faudree–Lehel conjecture on the irregularity strength of regular graphs

The *irregularity strength* $s(G)$ of a graph $G$ is the smallest positive integer $k$ such that
the edges of $G$ can be assigned weights from $\{1, 2, \dots, k\}$ so that the weighted degrees of
all vertices are pairwise distinct, where the weighted degree of a vertex is the sum of the
weights of the edges incident to it.

For a $d$-regular graph $G$ on $n$ vertices with $d \ge 2$, a counting argument gives
$s(G) \ge \lceil (n + d - 1)/d \rceil$. In 1987 Faudree and Lehel conjectured that, conversely,
there is an absolute constant $C$ such that $s(G) \le n/d + C$ for every such graph. The best
general bound is $s(G) \le 6\lceil n/d \rceil$ (Kalkowski, Karoński and Pfender, 2011). The
conjecture has been confirmed asymptotically for degrees that are neither very small nor very
close to $n$ (Przybyło, 2019), and asymptotically in a generalised form for graphs of minimum
degree $\delta$ (Przybyło and Wei, 2023), but it remains open in general.

*References:*
- [Weisstein, Eric W. "Irregularity Strength." From MathWorld](https://mathworld.wolfram.com/IrregularityStrength.html)
- R. J. Faudree and J. Lehel, *Bound on the irregularity strength of regular graphs*, Colloq.
  Math. Soc. János Bolyai 52, Combinatorics, Eger (1987), 247–256.
- M. Kalkowski, M. Karoński and F. Pfender, *A new upper bound for the irregularity strength of
  graphs*, SIAM J. Discrete Math. 25 (2011), 1319–1321.
- J. Przybyło, *Asymptotic confirmation of the Faudree-Lehel conjecture on irregularity strength
  for all but extreme degrees*, J. Graph Theory 100 (2022), [arXiv:1912.07858](https://arxiv.org/abs/1912.07858).
- J. Przybyło and F. Wei, *On the asymptotic confirmation of the Faudree–Lehel conjecture for
  general graphs*, Combinatorica 43 (2023), 791–826.
- [Gallian, A dynamic survey of graph labeling](https://doi.org/10.37236/27)
-/

@[expose] public section

namespace FaudreeLehelConjecture

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- The weighted degree of a vertex `v` under an edge weighting `w`: the sum of the weights of
the edges incident to `v`. -/
@[category API, AMS 5]
def weightedDegree (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.incidenceFinset v, w e

/-- An edge weighting `w` of `G` with weights in $\{1, \dots, k\}$ is *irregular* if the
weighted degrees of all vertices are pairwise distinct. -/
@[category API, AMS 5]
def IsIrregularWeighting (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (w : Sym2 V → ℕ) :
    Prop :=
  (∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ k) ∧ Function.Injective (weightedDegree G w)

/-- The *irregularity strength* $s(G)$: the least $k$ admitting an irregular weighting of the
edges of $G$ with weights in $\{1, \dots, k\}$. (If no such weighting exists this is $0$.) -/
@[category API, AMS 5]
noncomputable def irregularityStrength (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {k | ∃ w : Sym2 V → ℕ, IsIrregularWeighting G k w}

/--
**The Faudree–Lehel conjecture (1987).** There is an absolute constant $C$ such that
$s(G) \le n / d + C$ for every $d$-regular graph $G$ on $n$ vertices with $d \ge 2$.
-/
@[category research open, AMS 5]
theorem faudree_lehel_conjecture :
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), 2 ≤ d → G.IsRegularOfDegree d →
        (irregularityStrength G : ℝ) ≤ (Fintype.card V : ℝ) / d + C := by
  sorry

/-- A weighting that is irregular for bound $k$ is also irregular for any larger bound. -/
@[category API, AMS 5]
theorem IsIrregularWeighting.mono {G : SimpleGraph V} [DecidableRel G.Adj] {k k' : ℕ}
    {w : Sym2 V → ℕ} (h : IsIrregularWeighting G k w) (hk : k ≤ k') :
    IsIrregularWeighting G k' w :=
  ⟨fun e he => ⟨(h.1 e he).1, (h.1 e he).2.trans hk⟩, h.2⟩

/-- If $G$ has an irregular weighting with weights at most $k$, then $s(G) \le k$. -/
@[category API, AMS 5]
theorem irregularityStrength_le {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {w : Sym2 V → ℕ} (h : IsIrregularWeighting G k w) : irregularityStrength G ≤ k :=
  Nat.sInf_le ⟨w, h⟩

/-- The path $0 - 1 - 2$. -/
def path3 : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
instance : DecidableRel path3.Adj := by unfold path3; infer_instance

/-- Giving both edges of the path $0 - 1 - 2$ weight $1$ yields weighted degrees $1, 2, 1$:
the two endpoints agree, so this is not irregular. -/
@[category test, AMS 5]
theorem not_injective_weightedDegree_path3 :
    ¬ Function.Injective (weightedDegree path3 (fun _ => 1)) := by
  intro h
  have h0 : weightedDegree path3 (fun _ => 1) 0 = 1 := by decide
  have h2 : weightedDegree path3 (fun _ => 1) 2 = 1 := by decide
  have := h (h0.trans h2.symm)
  exact absurd this (by decide)

/-- The path $0 - 1 - 2$, with its edges weighted $1$ and $2$, has weighted degrees
$1, 3, 2$. So $s(P_3) \le 2$. -/
@[category test, AMS 5]
theorem irregularityStrength_path3_le_two : irregularityStrength path3 ≤ 2 := by
  refine irregularityStrength_le (w := Sym2.lift ⟨fun u v => max u.val v.val, fun u v =>
    max_comm u.val v.val⟩) ⟨?_, ?_⟩ <;> decide

/-- The weighting of the edges of $K_3$ that labels them $1, 2, 3$. -/
@[category API, AMS 5]
def weightsK3 : Sym2 (Fin 3) → ℕ := Sym2.lift ⟨fun u v => 4 - (u.val + v.val), fun u v => by
    show 4 - (u.val + v.val) = 4 - (v.val + u.val); rw [Nat.add_comm]⟩

/-- The weighting of $K_3$ by $1, 2, 3$ is irregular. -/
@[category test, AMS 5]
theorem isIrregularWeighting_weightsK3 :
    IsIrregularWeighting (⊤ : SimpleGraph (Fin 3)) 3 weightsK3 := by
  constructor <;> decide

/-- The triangle $K_3$ is $2$-regular. Weighting its edges $1, 2, 3$ gives weighted degrees
$3, 4, 5$, so $s(K_3) \le 3$. -/
@[category test, AMS 5]
theorem irregularityStrength_completeGraph_three_le_three :
    irregularityStrength (⊤ : SimpleGraph (Fin 3)) ≤ 3 :=
  irregularityStrength_le isIrregularWeighting_weightsK3

/-- A triangle has only three edges, so any weighting of $K_3$ with weights in $\{1, 2\}$ gives
two edges the same weight, and then the common vertex of those two edges and the opposite vertex
have equal weighted degrees. Hence no such weighting is irregular, and $s(K_3) \ge 3$. -/
@[category test, AMS 5]
theorem three_le_irregularityStrength_completeGraph_three :
    3 ≤ irregularityStrength (⊤ : SimpleGraph (Fin 3)) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨w, hw, hinj⟩ := Nat.sInf_mem (s := {k | ∃ w : Sym2 (Fin 3) → ℕ,
      IsIrregularWeighting (⊤ : SimpleGraph (Fin 3)) k w}) ⟨3, weightsK3, isIrregularWeighting_weightsK3⟩
  have hk : irregularityStrength (⊤ : SimpleGraph (Fin 3)) < 3 := hlt
  have hb : ∀ a b : Fin 3, a ≠ b → 1 ≤ w s(a, b) ∧ w s(a, b) ≤ 2 := by
    intro a b hab
    have := hw _ (by simp [hab] : s(a, b) ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset)
    have hk' : sInf {k | ∃ w : Sym2 (Fin 3) → ℕ,
        IsIrregularWeighting (⊤ : SimpleGraph (Fin 3)) k w} < 3 := hk
    omega
  have hd : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      weightedDegree (⊤ : SimpleGraph (Fin 3)) w a = w s(a, b) + w s(a, c) := by
    intro a b c hab hac hbc
    have hi : (⊤ : SimpleGraph (Fin 3)).incidenceFinset a = {s(a, b), s(a, c)} := by
      revert hab hac hbc; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    rw [weightedDegree, hi, Finset.sum_pair]
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨h1, -⟩
    · exact hbc h
    · exact hac h1
  have e01 := hb 0 1 (by decide)
  have e02 := hb 0 2 (by decide)
  have e12 := hb 1 2 (by decide)
  have d0 := hd 0 1 2 (by decide) (by decide) (by decide)
  have d1 := hd 1 0 2 (by decide) (by decide) (by decide)
  have d2 := hd 2 0 1 (by decide) (by decide) (by decide)
  rw [Sym2.eq_swap (a := (1 : Fin 3)) (b := 0)] at d1
  rw [Sym2.eq_swap (a := (2 : Fin 3)) (b := 0), Sym2.eq_swap (a := (2 : Fin 3)) (b := 1)] at d2
  have n01 : weightedDegree (⊤ : SimpleGraph (Fin 3)) w 0 ≠ weightedDegree (⊤ : SimpleGraph (Fin 3)) w 1 :=
    fun h => absurd (hinj h) (by decide)
  have n02 : weightedDegree (⊤ : SimpleGraph (Fin 3)) w 0 ≠ weightedDegree (⊤ : SimpleGraph (Fin 3)) w 2 :=
    fun h => absurd (hinj h) (by decide)
  have n12 : weightedDegree (⊤ : SimpleGraph (Fin 3)) w 1 ≠ weightedDegree (⊤ : SimpleGraph (Fin 3)) w 2 :=
    fun h => absurd (hinj h) (by decide)
  omega

/-- The irregularity strength of the triangle is $3$. -/
@[category test, AMS 5]
theorem irregularityStrength_completeGraph_three :
    irregularityStrength (⊤ : SimpleGraph (Fin 3)) = 3 :=
  le_antisymm irregularityStrength_completeGraph_three_le_three
    three_le_irregularityStrength_completeGraph_three

end FaudreeLehelConjecture
