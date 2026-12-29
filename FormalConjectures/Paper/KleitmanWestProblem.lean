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
# The Kleitman–West problem

Two distinct $r$-element subsets $A, B \subseteq \{0, \dots, n - 1\}$ are *adjacent* in the
Johnson graph $J(n, r)$ if $|A \cap B| = r - 1$. The Kleitman–West problem, equivalently the
edge-isoperimetric problem on $J(n, r)$, asks for the maximum number $M_r(n, m)$ of unordered
adjacent pairs in an $m$-element family $\mathcal{F} \subseteq \binom{[n]}{r}$ for all
$1 \le r \le n$ and $0 \le m \le \binom{n}{r}$.

*References:*
- [AK78] R. Ahlswede and G. O. H. Katona, *Graphs with maximal number of adjacent pairs of edges*,
  Acta Math. Acad. Sci. Hungar. 32 (1978), 97–120.
- [Ha91] L. H. Harper, *On a problem of Kleitman and West*, Discrete Math. 93 (1991), 169–182.
- [BL91] B. Bollobás and I. Leader, *Edge-isoperimetric inequalities in the grid*,
  Combinatorica 11 (1991), 299–314.
- [DGS16] S. Das, W. Gan, and B. Sudakov, *The minimum number of disjoint pairs in set systems
  and related problems*, Combinatorica 36 (2016), 623–660.
- [Ze26] J. Zeng, *Uniform asymptotics for the Kleitman–West problem*, arXiv:2611.05162 (2026).
-/

@[expose] public section

namespace KleitmanWestProblem

/-- The number of unordered adjacent pairs $\{A, B\} \subseteq \mathcal{F}$ in the Johnson graph
$J(n, r)$, where two distinct $r$-element subsets are adjacent if $|A \cap B| + 1 = r$. -/
def adjacentPairsCount (n r : ℕ) (F : Finset (Finset (Fin n))) : ℕ :=
  (F.offDiag.filter (fun p => (p.1 ∩ p.2).card + 1 = r)).card / 2

/-- The collection of all $m$-element families of $r$-element subsets of $\operatorname{Fin} n$. -/
def kUniformFamilies (n r m : ℕ) : Finset (Finset (Finset (Fin n))) :=
  (Finset.univ.powersetCard r).powersetCard m

/-- The Kleitman–West maximum $M_r(n, m)$: the maximum number of unordered adjacent pairs in an
$m$-element family of $r$-element subsets of $\operatorname{Fin} n$. -/
def kleitmanWestMax (n r m : ℕ) : ℕ :=
  (kUniformFamilies n r m).sup (adjacentPairsCount n r)

def kleitman_west_problem.answer : ℕ → ℕ → ℕ → ℕ := sorry

/--
**The Kleitman–West problem** (Kleitman and West, c. 1978; see [Ha91, DGS16, Ze26]).

Determine the maximum number $M_r(n, m)$ of unordered adjacent pairs in an $m$-element family of
$r$-element subsets of an $n$-element set for all $1 \le r \le n$ and $0 \le m \le \binom{n}{r}$.
-/
@[category research open, question value, AMS 5]
theorem kleitman_west_problem {n r m : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (hm : m ≤ n.choose r) :
    kleitmanWestMax n r m = kleitman_west_problem.answer n r m := by
  sorry

/-- Every family $\mathcal{F}$ has at most $\binom{|\mathcal{F}|}{2}$ unordered adjacent pairs. -/
@[category API, AMS 5]
theorem adjacentPairsCount_le_choose_two (n r : ℕ) (F : Finset (Finset (Fin n))) :
    adjacentPairsCount n r F ≤ F.card.choose 2 := by
  rw [adjacentPairsCount, Nat.choose_two_right]
  apply Nat.div_le_div_right
  calc
    (F.offDiag.filter (fun p => (p.1 ∩ p.2).card + 1 = r)).card
      ≤ F.offDiag.card := Finset.card_filter_le _ _
    _ = F.card * F.card - F.card := Finset.offDiag_card F
    _ = F.card * (F.card - 1) := by rw [Nat.mul_sub_one]

/-- The Kleitman–West maximum $M_r(n, m)$ is at most $\binom{m}{2}$. -/
@[category API, AMS 5]
theorem kleitmanWestMax_le_choose_two (n r m : ℕ) :
    kleitmanWestMax n r m ≤ m.choose 2 := by
  refine Finset.sup_le fun F hF => ?_
  have hcard : F.card = m := (Finset.mem_powersetCard.mp hF).2
  simpa [hcard] using adjacentPairsCount_le_choose_two n r F

/-- For $m = 0$, $M_r(n, 0) = 0$. -/
@[category test, AMS 5]
theorem kleitmanWestMax_zero (n r : ℕ) : kleitmanWestMax n r 0 = 0 :=
  Nat.eq_zero_of_le_zero (kleitmanWestMax_le_choose_two n r 0)

/-- For $m = 1$, $M_r(n, 1) = 0$. -/
@[category test, AMS 5]
theorem kleitmanWestMax_one (n r : ℕ) : kleitmanWestMax n r 1 = 0 :=
  Nat.eq_zero_of_le_zero (kleitmanWestMax_le_choose_two n r 1)

/-- For $r = 1$, the Johnson graph $J(n, 1)$ is the complete graph $K_n$, so every $m$-element
family of singletons attains $M_1(n, m) = \binom{m}{2}$. -/
@[category test, AMS 5]
theorem kleitmanWestMax_r_eq_one {n m : ℕ} (hm : m ≤ n) :
    kleitmanWestMax n 1 m = m.choose 2 := by
  apply le_antisymm (kleitmanWestMax_le_choose_two n 1 m)
  have hcard_univ : m ≤ (Finset.univ.powersetCard 1 : Finset (Finset (Fin n))).card := by
    simpa [Finset.card_powersetCard, Fintype.card_fin] using hm
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hcard_univ
  have hFmem : F ∈ kUniformFamilies n 1 m := Finset.mem_powersetCard.mpr ⟨hFsub, hFcard⟩
  have hcount : adjacentPairsCount n 1 F = m.choose 2 := by
    rw [adjacentPairsCount, Nat.choose_two_right]
    have hfilt : F.offDiag.filter (fun p => (p.1 ∩ p.2).card + 1 = 1) = F.offDiag := by
      refine Finset.filter_true_of_mem fun p hp => ?_
      rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
      have h1 : p.1.card = 1 := (Finset.mem_powersetCard.mp (hFsub hp1)).2
      have h2 : p.2.card = 1 := (Finset.mem_powersetCard.mp (hFsub hp2)).2
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h2
      have hab : a ≠ b := by
        intro h
        exact hne (by rw [ha, hb, h])
      have hinter : p.1 ∩ p.2 = ∅ := by
        rw [ha, hb]
        exact Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr hab)
      simp [hinter]
    rw [hfilt, Finset.offDiag_card, hFcard, Nat.mul_sub_one]
  calc
    m.choose 2 = adjacentPairsCount n 1 F := hcount.symm
    _ ≤ kleitmanWestMax n 1 m := Finset.le_sup (f := adjacentPairsCount n 1) hFmem

end KleitmanWestProblem
