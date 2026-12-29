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
public import FormalConjectures.Mathoverflow.«210811»

/-!
# Toughness and Hamiltonian cycles

A graph $G$ is $t$-tough if deleting any set $S$ of vertices that disconnects the graph leaves at
most $|S| / t$ components. Every Hamiltonian graph is $1$-tough. Chvátal conjectured that there is
a constant $t_0$ such that every $t_0$-tough graph on at least three vertices is Hamiltonian. The
survey [BBS06] asks: "If so, what is the smallest such $t_0$?" The preprint [CFS26] claims a proof of
the conjecture. The smallest constant is not known.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Graph_toughness)
- [Ch73] Chvátal, Václav, *Tough graphs and Hamiltonian circuits*. Discrete Math. 5 (1973), 215-228.
- [BBV00] Bauer, Douglas and Broersma, Hajo and Veldman, Henk Jan, *Not every 2-tough graph is
  Hamiltonian*. Discrete Appl. Math. 99 (2000), 317-321.
- [BBS06] Bauer, Douglas and Broersma, Hajo and Schmeichel, Edward, *Toughness in graphs - a survey*.
  Graphs Combin. 22 (2006), 1-35.
- [KaKa17] Kabela, Adam and Kaiser, Tomáš, *10-tough chordal graphs are Hamiltonian*.
  J. Combin. Theory Ser. B 122 (2017), 417-427.
- [CFS26] Chen, Guantao and Folz, Frederic and Shan, Songling, *A proof of Chvátal's toughness
  conjecture and cycles of consecutive lengths*. Preprint, December 2026, not yet refereed.
  [arXiv:2612.22466](https://arxiv.org/abs/2612.22466)
-/

@[expose] public section

open SimpleGraph Mathoverflow210811

namespace GraphToughness

/-- The real number $t$ forces Hamiltonian cycles if every finite $t$-tough graph on at least three
vertices is Hamiltonian. -/
def ForcesHamiltonian (t : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → IsTough G t → G.IsHamiltonian

/-- If $t$ forces Hamiltonian cycles, then so does every larger number. -/
@[category API, AMS 5]
theorem ForcesHamiltonian.mono {t t' : ℝ} (h : ForcesHamiltonian t) (ht : t ≤ t') :
    ForcesHamiltonian t' := fun V _ _ G hV hG => h V G hV (hG.anti ht)

def smallest_toughness.answer : ℝ := sorry

/--
What is the smallest $t_0$ such that every $t_0$-tough graph on at least three vertices is
Hamiltonian [BBS06]?

We ask for the infimum, since a smallest value might not be attained. If there is such a $t_0$ at all
(`chvatal_toughness_conjecture`), the infimum is at least $9/4$ [BBV00], see
`smallest_toughness.variants.nine_fourths`; otherwise it is $0$ by convention.
-/
@[category research open, question value, AMS 5]
theorem smallest_toughness : sInf {t : ℝ | ForcesHamiltonian t} = smallest_toughness.answer := by
  sorry

/--
**Chvátal's toughness conjecture** [Ch73]: there is a constant $t_0$ such that every $t_0$-tough
graph on at least three vertices is Hamiltonian.

Chen, Folz and Shan [CFS26, Theorem 1.2] claim a proof with the constant $10^{29}$, and published a
[Lean proof](https://github.com/Altifina-Dev/chvatal-toughness) with the constant $10^{52}$. The
preprint has not yet been refereed and no Palomar entry was found, so the conjecture is kept open
here.
-/
@[category research open, AMS 5]
theorem chvatal_toughness_conjecture : ∃ t₀ : ℝ, ForcesHamiltonian t₀ := by
  sorry

/-- Bauer, Broersma and Veldman [BBV00]: for every $\varepsilon > 0$ there is a
$(9/4 - \varepsilon)$-tough graph without a Hamiltonian path. -/
@[category research solved, AMS 5,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000083&version=1"]
theorem smallest_toughness.variants.nine_fourths (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      3 ≤ Fintype.card V ∧ IsTough G (9 / 4 - ε) ∧
        ∀ (a b : V) (p : G.Walk a b), ¬ p.IsHamiltonian := by
  sorry

/-- The conjecture, usually attributed to Chvátal, that every $2$-tough graph on at least three
vertices is Hamiltonian is false [BBV00]. -/
@[category research solved, AMS 5,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000083&version=1"]
theorem smallest_toughness.variants.two : ¬ ForcesHamiltonian 2 := by
  sorry

/-- Every $10$-tough chordal graph on at least three vertices is Hamiltonian [KaKa17]. -/
@[category research solved, AMS 5]
theorem smallest_toughness.variants.chordal (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V) (hG : G.IsChordal) (h : IsTough G 10) :
    G.IsHamiltonian := by
  sorry

/-- Every graph is $0$-tough, so $0$ does not force Hamiltonian cycles. -/
@[category test, AMS 5]
theorem not_forcesHamiltonian_zero : ¬ ForcesHamiltonian 0 := fun h =>
  not_isHamiltonian_bot_of_card_ne_one (α := Fin 3) (by simp)
    (h (Fin 3) ⊥ (by simp) (isTough_zero _))

end GraphToughness
