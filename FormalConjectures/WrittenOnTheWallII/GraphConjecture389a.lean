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
# Written on the Wall II - Conjecture 389a

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture389a

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The $k$-th entry $d_k$ of the nondecreasing degree sequence $d_1 \le \dots \le d_n$,
for $1 \le k \le n$. -/
noncomputable def sortedDegree (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (degreeSequence G).getD (k - 1) 0

/--
WOWII [Conjecture 389a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le |M| \, (q + |A_2|) - 1,$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$), $M$ is the set of vertices whose degree
is the smallest mode of the degree sequence, $q$ is the first quartile of the degree sequence,
and $A_2$ is the set of vertices of degree at most two.

$|M|$ is the largest multiplicity of a degree, `degreeSequenceMultiplicity G`. WOWII definition 96
defines the first quartile as the entry $d_{n/4}$ and gives no rounding rule. This statement
assumes that $4$ divides $n$; the variants round the index down or up.
-/
@[category research open, AMS 5]
theorem conjecture389a (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) (h4 : 4 ∣ Fintype.card α) :
    let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
    (G.kDominationNumber 2 : ℤ) ≤
      degreeSequenceMultiplicity G * (sortedDegree G (Fintype.card α / 4) + A2.card) - 1 := by
  sorry

/-- An 11-vertex counterexample to the floor variant (graph6 `J??FFfwt{__`): two pendant
vertices, degree sequence $1, 1, 3, 3, 4, 4, 5, 5, 6, 6, 8$ and $\gamma_2 = 6$. -/
abbrev floorCounterexample : SimpleGraph (Fin 11) :=
  SimpleGraph.fromRel fun i j => (i.val, j.val) ∈
    [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7),
     (2, 8), (3, 7), (3, 8), (3, 9), (3, 10), (4, 8), (5, 9), (6, 7), (6, 9), (7, 9), (8, 9),
     (9, 10)]

instance : DecidableRel floorCounterexample.Adj := by
  unfold floorCounterexample
  infer_instance

/-- The counterexample is connected: every vertex is joined to vertex $9$ by a path of length at
most two. -/
@[category test, AMS 5]
theorem floorCounterexample_connected : floorCounterexample.Connected := by
  have h : ∀ v, floorCounterexample.Reachable 9 v := by
    have hadj : ∀ v : Fin 11, floorCounterexample.Adj 9 v ∨ v = 9 ∨ v = 2 ∨ v = 4 := by decide
    intro v
    rcases hadj v with h | rfl | rfl | rfl
    · exact h.reachable
    · rfl
    · exact (show floorCounterexample.Adj 9 6 by decide).reachable.trans
        (show floorCounterexample.Adj 6 2 by decide).reachable
    · exact (show floorCounterexample.Adj 9 8 by decide).reachable.trans
        (show floorCounterexample.Adj 8 4 by decide).reachable
  exact SimpleGraph.Connected.mk fun u v => (h u).symm.trans (h v)

/-- No set of at most five vertices 2-dominates the counterexample. -/
@[category test, AMS 5]
theorem floorCounterexample_six_le_card (D : Finset (Fin 11))
    (hD : floorCounterexample.IsKDominating 2 D) : 6 ≤ D.card := by
  revert D
  unfold SimpleGraph.IsKDominating
  decide +kernel

/-- The counterexample has 2-domination number at least $6$. -/
@[category test, AMS 5]
theorem floorCounterexample_kDominationNumber : 6 ≤ floorCounterexample.kDominationNumber 2 := by
  have hne : {n | ∃ D, floorCounterexample.IsKDominating 2 D ∧ D.card = n}.Nonempty :=
    ⟨_, Finset.univ, by simp [SimpleGraph.IsKDominating], rfl⟩
  obtain ⟨D, hD, hc⟩ := Nat.sInf_mem hne
  unfold SimpleGraph.kDominationNumber
  rw [← hc]
  exact floorCounterexample_six_le_card D hD

/-- The sorted degree sequence of the counterexample. -/
@[category test, AMS 5]
theorem floorCounterexample_degreeSequence :
    degreeSequence floorCounterexample = [1, 1, 3, 3, 4, 4, 5, 5, 6, 6, 8] := by
  have hm : (Finset.univ.val.map fun v : Fin 11 => floorCounterexample.degree v) =
      (([1, 1, 3, 3, 4, 4, 5, 5, 6, 6, 8] : List ℕ) : Multiset ℕ) := by
    decide
  unfold degreeSequence
  rw [hm, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (by decide)

/--
WOWII Conjecture 389a for every $n > 2$, with the first quartile $q = d_k$ for
$k = \max(1, \lfloor n/4 \rfloor)$.

This variant is false. The graph `floorCounterexample` on $n = 11$ vertices has $k = 2$,
$q = d_2 = 1$, two vertices of degree at most two and largest degree multiplicity $2$, so the
right-hand side is $2 \cdot (1 + 2) - 1 = 5$, while $\gamma_2 = 6$. An exhaustive search shows
there is no counterexample on at most $10$ vertices. Found by Juan Oliver.
-/
@[category research solved, AMS 5]
theorem conjecture389a.variants.floor :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
      (G.kDominationNumber 2 : ℤ) ≤ degreeSequenceMultiplicity G *
        (sortedDegree G (max 1 (Fintype.card α / 4)) + A2.card) - 1 := by
  intro h
  have hb := h (Fin 11) floorCounterexample floorCounterexample_connected (by simp)
  have hM : degreeSequenceMultiplicity floorCounterexample = 2 := by
    unfold degreeSequenceMultiplicity
    rw [floorCounterexample_degreeSequence]
    decide
  have hq : sortedDegree floorCounterexample (max 1 (Fintype.card (Fin 11) / 4)) = 1 := by
    unfold sortedDegree
    rw [floorCounterexample_degreeSequence]
    decide
  have hA : (Finset.univ.filter fun v => floorCounterexample.degree v ≤ 2).card = 2 := by
    decide
  simp only [hM, hq, hA] at hb
  have := floorCounterexample_kDominationNumber
  omega

/--
WOWII Conjecture 389a for every $n > 2$, with the first quartile $q = d_{\lceil n/4 \rceil}$.
-/
@[category research open, AMS 5]
theorem conjecture389a.variants.ceil (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 2 < Fintype.card α) :
    let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
    (G.kDominationNumber 2 : ℤ) ≤ degreeSequenceMultiplicity G *
      (sortedDegree G ((Fintype.card α + 3) / 4) + A2.card) - 1 := by
  sorry

end WrittenOnTheWallII.GraphConjecture389a
