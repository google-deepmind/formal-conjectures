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
# Erdős Problem 628

*References:*
- [erdosproblems.com/628](https://www.erdosproblems.com/628)
- [BKPS09] Balogh, József and Kostochka, Alexandr V. and Prince, Noah and Stiebitz, Michael,
  *The Erdős-Lovász Tihany conjecture for quasi-line graphs*. Discrete Math. (2009), 3985-3991.
- [BrJu69] Brown, W. G. and Jung, H. A., *On odd circuits in chromatic graphs*. Acta Math. Acad.
  Sci. Hungar. (1969), 129-134.
- [Er68b] Erdős, P., *Problem 2*. Theory of Graphs (1968), 361.
- [So22] Song, Zi-Xia, *A survey on the Erdős-Lovász Tihany conjecture*. Adv. Math. (China)
  (2022), 259--274.
- [RS16] Rolek, M. and Song, Z.-X. (2017). "Double-critical graph conjecture for claw-free
  graphs." *Discrete Math.* 340, 1633--1638. [arXiv:1610.00636](https://arxiv.org/abs/1610.00636)
-/

@[expose] public section

namespace Erdos628

open SimpleGraph

/--
Let $G$ be a graph with chromatic number $k$ containing no $K_k$. If $a,b\geq 2$ and $a+b=k+1$
then must there exist two disjoint subgraphs of $G$ with chromatic numbers $\geq a$ and $\geq b$
respectively?
-/
@[category research open, AMS 5]
theorem erdos_628 (V : Type*) [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hG_chrom : G.chromaticNumber = (k : ℕ∞))
    (hG_clique : G.CliqueFree k)
    (a b : ℕ) (ha : a ≥ 2) (hb : b ≥ 2) (hab : a + b = k + 1) :
    ∃ (s : Set V),
      (G.induce s).chromaticNumber ≥ (a : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (b : ℕ∞) := by
  sorry

/- ## Variants and partial results -/

/--
Erdős [Er68b] originally asked about $a=b=3$ which was proved by Brown and Jung [BrJu69] (who in fact prove that $G$ must contain two vertex disjoint odd cycles)..
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000029&version=1"]
theorem erdos_628.variants.k_5_a_3_b_3 (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG_chrom : G.chromaticNumber = (5 : ℕ∞))
    (hG_clique : G.CliqueFree 5) :
    ∃ (s : Set V),
      (G.induce s).chromaticNumber ≥ (3 : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (3 : ℕ∞) := by
  sorry

/--
Balogh, Kostochka, Prince, and Stiebitz [BKPS09] proved the conjecture for quasi-line graphs.
-/
@[category research solved, AMS 5]
theorem erdos_628.variants.quasi_line (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG_quasi : IsQuasiLineGraph G)
    (k : ℕ)
    (hG_chrom : G.chromaticNumber = (k : ℕ∞))
    (hG_clique : G.CliqueFree k)
    (a b : ℕ) (ha : a ≥ 2) (hb : b ≥ 2) (hab : a + b = k + 1) :
    ∃ (s : Set V),
      (G.induce s).chromaticNumber ≥ (a : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (b : ℕ∞) := by
  sorry

/--
Balogh, Kostochka, Prince, and Stiebitz [BKPS09] proved the conjecture for graphs with independence number 2.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000032&version=1"]
theorem erdos_628.variants.independence_number_2 (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG_indep : G.indepNum = 2)
    (k : ℕ)
    (hG_chrom : G.chromaticNumber = (k : ℕ∞))
    (hG_clique : G.CliqueFree k)
    (a b : ℕ) (ha : a ≥ 2) (hb : b ≥ 2) (hab : a + b = k + 1) :
    ∃ (s : Set V),
      (G.induce s).chromaticNumber ≥ (a : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (b : ℕ∞) := by
  sorry

/-!
### The double-critical graph conjecture

A connected graph $G$ is *double-critical* if deleting the two endpoints of any edge of $G$
lowers the chromatic number by exactly $2$. Erdős and Lovász asked whether the complete graphs
are the only double-critical graphs. Rolek and Song [RS16, Conjecture 1.3] state this as the
double-critical graph conjecture; they derive it from the case of the Tihany conjecture in which
one part has chromatic number $2$ [RS16, Conjecture 1.1].
-/

variable {V : Type*} [Fintype V]

/-- The subgraph of $G$ induced by the vertices other than $x$ and $y$. -/
abbrev deleteTwo (G : SimpleGraph V) (x y : V) : SimpleGraph ({x, y}ᶜ : Set V) :=
  G.induce ({x, y}ᶜ : Set V)

/-- A finite graph $G$ is **double-critical** if it is connected and, for every edge $xy$ of $G$,
the chromatic number of $G - x - y$ equals the chromatic number of $G$ minus $2$. -/
def IsDoubleCritical (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ x y, G.Adj x y → (deleteTwo G x y).chromaticNumber + 2 = G.chromaticNumber

/-- The complete graph $K_n$ minus two distinct vertices is the complete graph on the remaining
$n - 2$ vertices. -/
@[category API, AMS 5]
theorem deleteTwo_completeGraph {n : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    (deleteTwo (completeGraph (Fin n)) x y).chromaticNumber = n - 2 := by
  have hcard : Fintype.card ({x, y}ᶜ : Set (Fin n)) = n - 2 := by
    rw [Fintype.card_compl_set]
    simp [hxy]
  have h2 : 2 ≤ n := by
    have := x.isLt; have := y.isLt
    have : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    omega
  rw [deleteTwo, induce_top, completeGraph_eq_top, chromaticNumber_top, hcard, ENat.natCast_sub]
  rfl

/--
**The Erdős–Lovász double-critical graph conjecture (1966).**

Every finite double-critical graph is a complete graph.
-/
@[category research open, AMS 5]
theorem erdos_628.variants.double_critical (G : SimpleGraph V) (hG : IsDoubleCritical G) :
    G = completeGraph V := by
  sorry

/-- Every complete graph $K_n$ with $n \ge 1$ is connected. -/
@[category API, AMS 5]
theorem completeGraph_connected {n : ℕ} (hn : 1 ≤ n) : (completeGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [completeGraph_eq_top]
  exact connected_top

/-- Every complete graph $K_n$ is double-critical. -/
@[category test, AMS 5]
theorem isDoubleCritical_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    IsDoubleCritical (completeGraph (Fin n)) := by
  refine ⟨completeGraph_connected hn, fun x y hxy => ?_⟩
  have hne : x ≠ y := (completeGraph (Fin n)).ne_of_adj hxy
  have h2 : 2 ≤ n := by
    have := x.isLt; have := y.isLt
    have : x.val ≠ y.val := fun h => hne (Fin.ext h)
    omega
  rw [deleteTwo_completeGraph hne, completeGraph_eq_top, chromaticNumber_top, Fintype.card_fin,
    tsub_add_cancel_of_le (by exact_mod_cast h2)]

/-- The single-vertex graph $K_1$ is double-critical. -/
@[category test, AMS 5]
theorem isDoubleCritical_completeGraph_one : IsDoubleCritical (completeGraph (Fin 1)) :=
  isDoubleCritical_completeGraph le_rfl

/-- $K_2$ minus its two vertices is the empty graph, which has chromatic number $0 = 2 - 2$. -/
@[category test, AMS 5]
theorem deleteTwo_completeGraph_two :
    (deleteTwo (completeGraph (Fin 2)) 0 1).chromaticNumber = 0 := by
  rw [deleteTwo_completeGraph (by decide : (0 : Fin 2) ≠ 1)]
  rfl

end Erdos628
