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
# Ramsey numbers

The (graph) Ramsey number $R(k,\ell)$ is the least natural number $n$ such that every simple graph
on $n$ vertices contains either a clique of size $k$ or an independent set of size $\ell$
(equivalently, the complement graph contains a clique of size $\ell$).

We formalize the classical open problem of determining $R(5,5)$, together with the currently best
known bounds $43 \le R(5,5) \le 46$.

Note: the diagonal Ramsey number $R(n,n)$ can also be formulated in terms of 2-colorings of
$2$-subsets, as `Combinatorics.hypergraphRamsey 2 n` (see `FormalConjecturesForMathlib/Combinatorics/Ramsey.lean`).

*References:*
- [Wikipedia: Ramsey number](https://en.wikipedia.org/wiki/Ramsey_number)
- [Rad] S. P. Radziszowski, *Small Ramsey Numbers*, Electronic Journal of Combinatorics, Dynamic
  Survey DS1. (Updated periodically.) https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS1
- [Exoo89] G. Exoo, *A lower bound for* $R(5,5)$, Journal of Graph Theory 13 (1989), 97–98.
  DOI: 10.1002/jgt.3190130113
- [AM24] V. Angeltveit and B. McKay, *$R(5,5) \le 46$*, arXiv:2409.15709 (2024).
- [Exoo89b] G. Exoo, *On two classical Ramsey numbers of the form $R(3,n)$*, SIAM Journal on
  Discrete Mathematics 2 (1989), 488–490. DOI: 10.1137/0402043
- [Ang25] V. Angeltveit, *$R(3,10) \le 41$*, Electronic Journal of Combinatorics 32(4) (2025),
  #P4.30. DOI: 10.37236/12936
- [Exoo12] G. Exoo, *On the Ramsey number $R(4,6)$*, Electronic Journal of Combinatorics 19(1)
  (2012), #P66. DOI: 10.37236/2102
- [MR97] B. D. McKay and S. P. Radziszowski, *Subgraph counting identities and Ramsey numbers*,
  Journal of Combinatorial Theory, Series B 69 (1997), 193–209. DOI: 10.1006/jctb.1996.1741
- [OEIS A212954](https://oeis.org/A212954)
- [MathWorld: Ramsey Number](https://mathworld.wolfram.com/RamseyNumber.html)
-/

@[expose] public section

namespace RamseyNumbers

/--
`IsGraphRamsey n k l` means that for every simple graph `G` on `n` vertices, either
- `G` contains a clique of size `k`, or
- the complement graph `Gᶜ` contains a clique of size `l` (equivalently, `G` contains an
  independent set of size `l`).
-/
def IsGraphRamsey (n k l : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ (Gᶜ).CliqueFree l)

/-- Monotonicity in the number of vertices. -/
@[category API, AMS 5]
theorem IsGraphRamsey.succ (n k l : ℕ) :
    IsGraphRamsey n k l → IsGraphRamsey (n + 1) k l := by
  intro h G
  -- Restrict to the induced subgraph on the first `n` vertices.
  let H : SimpleGraph (Fin n) := G.comap (Fin.castSuccEmb : Fin n ↪ Fin (n + 1))
  have emb : H ↪g G := SimpleGraph.Embedding.comap (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)) G
  have embc : (Hᶜ) ↪g (Gᶜ) := (SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun emb
  rintro ⟨hG, hGc⟩
  have hH : H.CliqueFree k := SimpleGraph.CliqueFree.comap emb.isContained hG
  have hHc : (Hᶜ).CliqueFree l := SimpleGraph.CliqueFree.comap embc.isContained hGc
  exact (h H) ⟨hH, hHc⟩

/-- Symmetry in the clique / independent set sizes. -/
@[category API, AMS 5]
theorem IsGraphRamsey.symm (n k l : ℕ) :
    IsGraphRamsey n k l ↔ IsGraphRamsey n l k := by
  constructor <;> intro h G
  · simpa [IsGraphRamsey, and_comm, and_left_comm, and_assoc] using h (Gᶜ)
  · simpa [IsGraphRamsey, and_comm, and_left_comm, and_assoc] using h (Gᶜ)

/-- The shared Ramsey number agrees with the clique-free formulation. -/
@[category API, AMS 5]
theorem classicalRamsey_eq_sInf (k l : ℕ) :
    SimpleGraph.classicalRamsey k l = sInf {n : ℕ | IsGraphRamsey n k l} := by
  classical
  simp only [SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey,
    IsGraphRamsey, not_and_or, SimpleGraph.not_cliqueFree_iff_top_isContained]

-- Notation used in the literature.
local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

def ramsey_number_five_five.answer : ℕ := sorry

/--
The open problem: determine the Ramsey number $R(5,5)$.

It is known that $43 \le R(5,5) \le 46$.
-/
@[category research open, question value, AMS 5]
theorem ramsey_number_five_five :
    R(5, 5) = ramsey_number_five_five.answer := by
  sorry

/--
Lower bound $43 \le R(5,5)$, equivalently: there exists a graph on $42$ vertices with no
$5$-clique and no independent set of size $5$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-14-000020"]
theorem ramsey_number_five_five_lower_bound :
    ∃ G : SimpleGraph (Fin 42), G.CliqueFree 5 ∧ (Gᶜ).CliqueFree 5 := by
  sorry

/--
Upper bound $R(5,5) \le 46$, i.e. every graph on $46$ vertices contains a $5$-clique or an
independent set of size $5$.
-/
@[category research solved, AMS 5]
theorem ramsey_number_five_five_upper_bound :
    IsGraphRamsey 46 5 5 := by
  sorry

/- ## Other small Ramsey numbers

Besides $R(5,5)$, several small Ramsey numbers are known exactly, while others (such as $R(6,6)$)
remain open. The values below are collected in the dynamic survey [Rad] (see also
[OEIS A212954]): the exact diagonal value $R(4,4) = 18$, the exact off-diagonal values $R(3,k)$
for $3 \le k \le 9$, and $R(4,5) = 25$. The first open cases with $k = 3$ and $k = 4$ are
$R(3,10)$ and $R(4,6)$. -/

/-- $R(3,3) = 6$. -/
@[category research solved, AMS 5]
theorem ramsey_number_three_three : R(3, 3) = 6 := by
  sorry

/-- $R(3,4) = 9$. -/
@[category research solved, AMS 5]
theorem ramsey_number_three_four : R(3, 4) = 9 := by
  sorry

/-- $R(3,5) = 14$. -/
@[category research solved, AMS 5]
theorem ramsey_number_three_five : R(3, 5) = 14 := by
  sorry

/-- $R(3,6) = 18$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000080"]
theorem ramsey_number_three_six : R(3, 6) = 18 := by
  sorry

/-- $R(3,7) = 23$. -/
@[category research solved, AMS 5]
theorem ramsey_number_three_seven : R(3, 7) = 23 := by
  sorry

/-- $R(3,8) = 28$. -/
@[category research solved, AMS 5]
theorem ramsey_number_three_eight : R(3, 8) = 28 := by
  sorry

/-- $R(3,9) = 36$ (Grinstead–Roberts). -/
@[category research solved, AMS 5]
theorem ramsey_number_three_nine : R(3, 9) = 36 := by
  sorry

/-- The diagonal Ramsey number $R(4,4) = 18$. -/
@[category research solved, AMS 5]
theorem ramsey_number_four_four : R(4, 4) = 18 := by
  sorry

/-- $R(4,5) = 25$ (McKay–Radziszowski). -/
@[category research solved, AMS 5]
theorem ramsey_number_four_five : R(4, 5) = 25 := by
  sorry

def ramsey_number_three_ten.answer : ℕ := sorry

/--
The Ramsey number $R(3,10)$ is unknown. It is known that $40 \le R(3,10) \le 41$
([Exoo89b], [Ang25]).
-/
@[category research open, question value, AMS 5]
theorem ramsey_number_three_ten : R(3, 10) = ramsey_number_three_ten.answer := by
  sorry

/--
Lower bound $40 \le R(3,10)$ [Exoo89b], equivalently: there exists a graph on $39$ vertices with
no $3$-clique and no independent set of size $10$.
-/
@[category research solved, AMS 5]
theorem ramsey_number_three_ten_lower_bound :
    ∃ G : SimpleGraph (Fin 39), G.CliqueFree 3 ∧ (Gᶜ).CliqueFree 10 := by
  sorry

/--
Upper bound $R(3,10) \le 41$ [Ang25], i.e. every graph on $41$ vertices contains a $3$-clique or
an independent set of size $10$.
-/
@[category research solved, AMS 5]
theorem ramsey_number_three_ten_upper_bound :
    IsGraphRamsey 41 3 10 := by
  sorry

def ramsey_number_four_six.answer : ℕ := sorry

/--
The Ramsey number $R(4,6)$ is unknown. The best published bounds are $36 \le R(4,6) \le 41$
([Exoo12], [MR97]). The survey [Rad] also reports an unpublished upper bound $R(4,6) \le 40$
by Angeltveit and McKay.
-/
@[category research open, question value, AMS 5]
theorem ramsey_number_four_six : R(4, 6) = ramsey_number_four_six.answer := by
  sorry

/--
Lower bound $36 \le R(4,6)$ [Exoo12], equivalently: there exists a graph on $35$ vertices with
no $4$-clique and no independent set of size $6$.
-/
@[category research solved, AMS 5]
theorem ramsey_number_four_six_lower_bound :
    ∃ G : SimpleGraph (Fin 35), G.CliqueFree 4 ∧ (Gᶜ).CliqueFree 6 := by
  sorry

/--
Upper bound $R(4,6) \le 41$ [MR97], i.e. every graph on $41$ vertices contains a $4$-clique or
an independent set of size $6$.
-/
@[category research solved, AMS 5]
theorem ramsey_number_four_six_upper_bound :
    IsGraphRamsey 41 4 6 := by
  sorry

def ramsey_number_six_six.answer : ℕ := sorry

/--
The diagonal Ramsey number $R(6,6)$ is unknown. The best published bounds recorded in [Rad] are
$102 \le R(6,6) \le 165$. The survey [Rad] also reports an unpublished upper bound
$R(6,6) \le 160$ by Angeltveit and McKay.
-/
@[category research open, question value, AMS 5]
theorem ramsey_number_six_six : R(6, 6) = ramsey_number_six_six.answer := by
  sorry

/--
Lower bound $102 \le R(6,6)$, equivalently: there exists a graph on $101$ vertices with no
$6$-clique and no independent set of size $6$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000080"]
theorem ramsey_number_six_six_lower_bound :
    ∃ G : SimpleGraph (Fin 101), G.CliqueFree 6 ∧ (Gᶜ).CliqueFree 6 := by
  sorry

/--
Upper bound $R(6,6) \le 165$, i.e. every graph on $165$ vertices contains a $6$-clique or an
independent set of size $6$.
-/
@[category research solved, AMS 5]
theorem ramsey_number_six_six_upper_bound :
    IsGraphRamsey 165 6 6 := by
  sorry

end RamseyNumbers
