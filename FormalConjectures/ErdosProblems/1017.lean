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
# Erdős Problem 1017

*References:*
- [erdosproblems.com/1017](https://www.erdosproblems.com/1017)
- [EGP66] Erdős, Paul and Goodman, A. W. and Pósa, Lajos,
  *The representation of a graph by set intersections*. Canadian J. Math. (1966), 106–112.
- [Er71] Erdős, P., *Some unsolved problems in graph theory and combinatorial analysis*.
  Combinatorial Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97–109.
- [GyKe17] Győri, Ervin and Keszegh, Balázs,
  *On the number of edge-disjoint triangles in $K_4$-free graphs*.
  Combinatorica (2017), 1113–1124.
- [Lo68] Lovász, L., *On covering of graphs*.
  Theory of Graphs (Proc. Colloq., Tihany, 1966) (1968), 231–236.
- [Pl26] Plasma AI, *An asymptotic formula for clique partitions above the Turán threshold*.
  [Paper and Lean proof](https://github.com/plasma-ai/erdos-1017), 2026.
-/

@[expose] public section

namespace Erdos1017

open SimpleGraph

/-- The least uniform bound on the number of cliques in an edge partition of an
$n$-vertex, $k$-edge graph. For infeasible parameters the value is zero. -/
noncomputable def f (n k : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = k →
    ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧ P.card ≤ m}

/-- Partitioning into individual edges gives the bound $f(n,k) \le k$. -/
@[category API, AMS 5]
theorem f_le (n k : ℕ) : f n k ≤ k := by
  classical
  apply Nat.sInf_le
  intro G hG
  obtain ⟨P, hP, hcard⟩ := G.exists_isCliqueEdgePartition_card_eq
  refine ⟨P, hP, ?_⟩
  simpa [hcard, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] using hG.le

/-- The infimum defining $f$ is an attained uniform bound. -/
@[category API, AMS 5]
theorem partition_card_le_f (n k : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.edgeSet.ncard = k) :
    ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧ P.card ≤ f n k := by
  classical
  have hne : {m : ℕ | ∀ H : SimpleGraph (Fin n), H.edgeSet.ncard = k →
      ∃ P : Finset (Finset (Fin n)), H.IsCliqueEdgePartition P ∧ P.card ≤ m}.Nonempty := by
    refine ⟨k, ?_⟩
    intro H hH
    obtain ⟨P, hP, hcard⟩ := H.exists_isCliqueEdgePartition_card_eq
    refine ⟨P, hP, ?_⟩
    simpa [hcard, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] using hH.le
  exact Nat.sInf_mem hne G hG

/-- A graph with no edges needs no cliques in its edge partition. -/
@[category test, AMS 5]
theorem f_zero (n : ℕ) : f n 0 = 0 := Nat.eq_zero_of_le_zero (f_le n 0)

/-- A proposed uniform bound is valid exactly when it is at least $f(n,k)$. -/
@[category API, AMS 5]
theorem f_le_iff (n k m : ℕ) : f n k ≤ m ↔
    ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = k →
      ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧ P.card ≤ m := by
  constructor
  · intro h G hG
    obtain ⟨P, hP, hcard⟩ := partition_card_le_f n k G hG
    exact ⟨P, hP, hcard.trans h⟩
  · intro h
    apply Nat.sInf_le
    exact h

/-- Impossible edge counts give the vacuous value zero and are excluded from the question. -/
@[category test, AMS 5]
theorem f_eq_zero_of_infeasible (n k : ℕ) (hk : n.choose 2 < k) : f n k = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [f_le_iff]
  intro G hG
  have hcard := G.card_edgeFinset_le_card_choose_two
  have : G.edgeFinset.card = k := by
    simpa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] using hG
  simp only [Fintype.card_fin, this] at hcard
  omega

namespace Benchmark

/-- The index `j = max 1 ⌈(1 - r) / r⌉₊` of the split value at `r`. -/
noncomputable def splitIndex (r : ℝ) : ℕ := max 1 ⌈(1 - r) / r⌉₊

/-- The split value `H(r) = (2(j + 1)r - (2j + 1)r² - 1) / (j(j + 1))`, with
`j = splitIndex r`, and `H(0) = 0`. -/
noncomputable def splitValue (r : ℝ) : ℝ :=
  if r = 0 then 0 else
    let j : ℝ := splitIndex r
    (-(2 * j + 1) * r ^ 2 + 2 * (j + 1) * r - 1) / (j * (j + 1))

/-- The upper end `(3 + √21)/6` of the interval of mixed parameters. -/
noncomputable def sigmaZero : ℝ := (3 + Real.sqrt 21) / 6

/-- The missing-edge density `(51 - 9√21)/100` up to which `W` is the split value. -/
noncomputable def epsilonStar : ℝ := (51 - 9 * Real.sqrt 21) / 100

/-- The denominator `s² + 8s + 2` of the mixed family's density and value. -/
def mixedDenominator (s : ℝ) : ℝ := s ^ 2 + 8 * s + 2

/-- The missing-edge density of the mixed family at the parameter `s`. -/
noncomputable def mixedDensity (s : ℝ) : ℝ :=
  (2 + 16 * s + 33 * s ^ 2 - 15 * s ^ 4) / (2 * mixedDenominator s ^ 2)

/-- The dual-certificate value of the mixed family at the parameter `s`. -/
noncomputable def mixedValue (s : ℝ) : ℝ :=
  (6 + 46 * s + 85 * s ^ 2 - 16 * s ^ 3 - 16 * s ^ 4) /
    (6 * mixedDenominator s ^ 2)

/-- The cubic `29s³ - 16s² - 14s - 2`, whose root in `[1, 11/10]` is `σ_d`. -/
def mixedRootPolynomial (s : ℝ) : ℝ := 29 * s ^ 3 - 16 * s ^ 2 - 14 * s - 2

/-- The root `σ_d` of `mixedRootPolynomial` in `[1, 11/10]`, as the infimum of the roots there. -/
noncomputable def sigmaD : ℝ :=
  sInf {s : ℝ | s ∈ Set.Icc 1 (11 / 10) ∧ mixedRootPolynomial s = 0}

/-- The missing-edge density of the mixed family at `σ_d`, beyond which `W(e) = e`. -/
noncomputable def epsilonD : ℝ := mixedDensity sigmaD

/-- For `e ∈ [epsilonStar, epsilonD]`, the mixed parameter in `[σ_d, (3 + √21)/6]`
with missing-edge density `e`, as the infimum of the solutions. -/
noncomputable def mixedInverse (e : ℝ) : ℝ :=
  sInf {s : ℝ | s ∈ Set.Icc sigmaD sigmaZero ∧ mixedDensity s = e}

/-- The curve `W`: the split value `H(√(2e))` up to `epsilonStar`, the mixed
family's value up to `epsilonD`, and `e` beyond. -/
noncomputable def mixedCurve (e : ℝ) : ℝ :=
  if e ≤ epsilonStar then splitValue (Real.sqrt (2 * e))
  else if e ≤ epsilonD then mixedValue (mixedInverse e)
  else e

/-- The denominator `z² + z - 1` of the two-head family's density and value. -/
def twoHeadDenominator (z : ℝ) : ℝ := z ^ 2 + z - 1

/-- The missing-edge density of the two-head family at the parameter `z`. -/
noncomputable def twoHeadDensity (z : ℝ) : ℝ :=
  z ^ 2 * (13 * z ^ 2 - 16 * z + 5) / (16 * twoHeadDenominator z ^ 2)

/-- The dual-certificate value of the two-head family at the parameter `z`. -/
noncomputable def twoHeadValue (z : ℝ) : ℝ :=
  twoHeadDensity z + (3 * z - 2) ^ 2 * (1 - z) * (3 * z - 1) /
    (24 * twoHeadDenominator z ^ 2)

/-- The quartic `-95z⁴ + 18z³ + 193z² - 168z + 40`, whose root in `[3/4, 4/5]` is `z_c`. -/
def twoHeadRootPolynomial (z : ℝ) : ℝ :=
  -95 * z ^ 4 + 18 * z ^ 3 + 193 * z ^ 2 - 168 * z + 40

/-- The root `z_c` of `twoHeadRootPolynomial` in `[3/4, 4/5]`, as the infimum of the roots there. -/
noncomputable def zC : ℝ :=
  sInf {z : ℝ | z ∈ Set.Icc (3 / 4) (4 / 5) ∧ twoHeadRootPolynomial z = 0}

/-- The missing-edge density `e_c` of the two-head family at `z_c`. -/
noncomputable def epsilonC : ℝ := twoHeadDensity zC

/-- For `e ∈ [epsilonC, 1/4]`, the two-head parameter in `[2/3, z_c]` with
missing-edge density `e`, as the infimum of the solutions. -/
noncomputable def twoHeadInverse (e : ℝ) : ℝ :=
  sInf {z : ℝ | z ∈ Set.Icc (2 / 3) zC ∧ twoHeadDensity z = e}

/-- The curve `E₂`: zero at `e = 0`, the split value `H(√(2e))` up to `e_c`, and
the two-head family's value beyond. -/
noncomputable def twoHeadCurve (e : ℝ) : ℝ :=
  if e = 0 then 0
  else if e ≤ epsilonC then splitValue (Real.sqrt (2 * e))
  else twoHeadValue (twoHeadInverse e)

end Benchmark

/-- The benchmark `B`: `d` up to density `1/4`, the larger of `W` and `E₂` at
`1/2 - d` below density `1/2`, and zero from `1/2` on. -/
noncomputable def erdos_1017.answer (d : ℝ) : ℝ :=
  if d ≤ 1 / 4 then d
  else if d < 1 / 2 then
    max (Benchmark.mixedCurve (1 / 2 - d)) (Benchmark.twoHeadCurve (1 / 2 - d))
  else 0

/-- Let $f(n,k)$ be such that every graph on $n$ vertices and $k$ edges can be partitioned
into at most $f(n,k)$ edge-disjoint complete graphs. Estimate $f(n,k)$ for $k>n^2/4$.

Plasma AI [Pl26] gives an explicit function $B$ such that $f(n,k) = n^2 B(k/n^2) + o(n^2)$
uniformly over all feasible edge counts $k$. -/
@[category research solved, question value, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-11-000003"]
theorem erdos_1017 :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ k : ℕ, k ≤ n.choose 2 →
        |(f n k : ℝ) / (n : ℝ) ^ 2 - erdos_1017.answer ((k : ℝ) / (n : ℝ) ^ 2)| < ε := by
  sorry

end Erdos1017
