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
# The Griggs–Yeh conjecture on $L(2,1)$-labelings

An *$L(2,1)$-labeling* of a graph $G$ is an assignment of nonnegative integers to the vertices of
$G$ such that labels of adjacent vertices differ by at least $2$, and labels of vertices at
distance $2$ differ by at least $1$. The *span* of such a labeling is the difference between its
largest and smallest labels, and $\lambda(G)$ denotes the minimum span of an $L(2,1)$-labeling
of $G$.

Griggs and Yeh (1992) conjectured that $\lambda(G) \le \Delta(G)^2$ for every graph $G$ with
maximum degree $\Delta(G) \ge 2$. They proved that $\lambda(G) \le \Delta^2 + 2\Delta$, Chang and
Kuo (1996) improved this to $\Delta^2 + \Delta$, and Gonçalves (2008) proved
$\lambda(G) \le \Delta^2 + \Delta - 2$. The conjecture is known for several classes of graphs,
such as paths, cycles, trees and graphs of diameter $2$, but remains open in general.

The hypothesis $\Delta(G) \ge 2$ is needed: for $K_2$ one has $\Delta = 1$ but
$\lambda(K_2) = 2 > 1$.

*References:*
- [D. West: L(2,1)-Labeling](https://dwest.web.illinois.edu/openp/L21.html)
- J. R. Griggs and R. K. Yeh, *Labelling graphs with a condition at distance 2*, SIAM J. Discrete
  Math. 5 (1992), 586–595.
- G. J. Chang and D. Kuo, *The $L(2,1)$-labeling problem on graphs*, SIAM J. Discrete Math. 9
  (1996), 309–316.
- D. Gonçalves, *On the $L(p,1)$-labelling of graphs*, Discrete Math. 308 (2008), 1405–1414.
- [Gallian, A dynamic survey of graph labeling](https://doi.org/10.37236/27)
-/

@[expose] public section

namespace GriggsYehConjecture

open SimpleGraph

variable {V : Type*}

/-- Two distinct vertices are at distance $2$ if they are not adjacent but have a common
neighbour. -/
@[category API, AMS 5]
def AtDistanceTwo (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v

/-- A labeling `f` of the vertices of `G` by natural numbers is an *$L(2,1)$-labeling* if adjacent
vertices receive labels differing by at least $2$, and vertices at distance $2$ receive labels
differing by at least $1$. -/
@[category API, AMS 5]
def IsL21Labeling (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ u v, G.Adj u v → 2 ≤ Nat.dist (f u) (f v)) ∧
  (∀ u v, AtDistanceTwo G u v → 1 ≤ Nat.dist (f u) (f v))

/-- The graph `G` has an $L(2,1)$-labeling of span at most `k`: all labels can be chosen in
$\{0, 1, \dots, k\}$. -/
@[category API, AMS 5]
def HasL21SpanAtMost (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → ℕ, IsL21Labeling G f ∧ ∀ v, f v ≤ k

/--
**The Griggs–Yeh conjecture (1992).** Every graph $G$ with maximum degree $\Delta(G) \ge 2$ has an
$L(2,1)$-labeling of span at most $\Delta(G)^2$.
-/
@[category research open, AMS 5]
theorem griggs_yeh_conjecture {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 2 ≤ G.maxDegree) : HasL21SpanAtMost G (G.maxDegree ^ 2) := by
  sorry

/-- Being at distance $2$ is symmetric. -/
@[category API, AMS 5]
theorem atDistanceTwo_comm {G : SimpleGraph V} {u v : V} :
    AtDistanceTwo G u v ↔ AtDistanceTwo G v u := by
  constructor
  · rintro ⟨hne, hadj, w, h1, h2⟩
    exact ⟨hne.symm, fun h => hadj h.symm, w, h2.symm, h1.symm⟩
  · rintro ⟨hne, hadj, w, h1, h2⟩
    exact ⟨hne.symm, fun h => hadj h.symm, w, h2.symm, h1.symm⟩

/-- Being at distance $2$ is decidable for finite graphs with decidable adjacency. -/
@[category API, AMS 5]
instance decidableAtDistanceTwo [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : Decidable (AtDistanceTwo G u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v))

/-- Adjacent vertices are not at distance $2$. -/
@[category API, AMS 5]
theorem not_atDistanceTwo_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    ¬ AtDistanceTwo G u v := fun h' => h'.2.1 h

/-- An $L(2,1)$-labeling of span at most $k$ is also one of span at most $k'$ for any $k' \ge k$. -/
@[category API, AMS 5]
theorem HasL21SpanAtMost.mono {G : SimpleGraph V} {k k' : ℕ} (h : HasL21SpanAtMost G k)
    (hk : k ≤ k') : HasL21SpanAtMost G k' := by
  obtain ⟨f, hf, hb⟩ := h
  exact ⟨f, hf, fun v => (hb v).trans hk⟩

/-- Every graph has an $L(2,1)$-labeling of span at most $2|V|$: label the vertices injectively by
even numbers. -/
@[category test, AMS 5]
theorem hasL21SpanAtMost_two_mul_card [Fintype V] (G : SimpleGraph V) :
    HasL21SpanAtMost G (2 * Fintype.card V) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨fun v => 2 * (e v).val, ⟨?_, ?_⟩, ?_⟩
  · intro u v huv
    have hne : (e u).val ≠ (e v).val := fun h => huv.ne (e.injective (Fin.ext h))
    simp only [Nat.dist]
    omega
  · intro u v huv
    have hne : (e u).val ≠ (e v).val := fun h => huv.1 (e.injective (Fin.ext h))
    simp only [Nat.dist]
    omega
  · intro v
    have hlt := (e v).isLt
    show 2 * (e v).val ≤ 2 * Fintype.card V
    omega

/-- The edgeless graph has an $L(2,1)$-labeling of span $0$: give every vertex the label $0$. -/
@[category test, AMS 5]
theorem hasL21SpanAtMost_bot (k : ℕ) : HasL21SpanAtMost (⊥ : SimpleGraph V) k := by
  refine ⟨fun _ => 0, ⟨?_, ?_⟩, fun _ => Nat.zero_le _⟩
  · intro u v h; exact absurd h (by simp)
  · rintro u v ⟨-, -, w, hw, -⟩; exact absurd hw (by simp)

/-- The complete graph $K_3$ (maximum degree $2$) has an $L(2,1)$-labeling of span $4 = 2^2$,
with labels $0, 2, 4$. -/
@[category test, AMS 5]
theorem hasL21SpanAtMost_completeGraph_three :
    HasL21SpanAtMost (⊤ : SimpleGraph (Fin 3)) 4 := by
  refine ⟨![0, 2, 4], ⟨?_, ?_⟩, ?_⟩ <;> decide

/-- The $5$-cycle $C_5$ (maximum degree $2$) has an $L(2,1)$-labeling of span $4 = 2^2$, with
labels $0, 2, 4, 1, 3$. -/
@[category test, AMS 5]
theorem hasL21SpanAtMost_cycleGraph_five :
    HasL21SpanAtMost (cycleGraph 5) 4 := by
  refine ⟨![0, 2, 4, 1, 3], ⟨?_, ?_⟩, ?_⟩ <;> decide

/-- $K_2$ has no $L(2,1)$-labeling of span at most $1$, although its maximum degree is $1$. -/
@[category test, AMS 5]
theorem not_hasL21SpanAtMost_completeGraph_two :
    ¬ HasL21SpanAtMost (⊤ : SimpleGraph (Fin 2)) 1 := by
  rintro ⟨f, ⟨hadj, -⟩, hb⟩
  have h := hadj 0 1 (by decide)
  simp only [Nat.dist] at h
  have b0 : f 0 ≤ 1 := hb 0
  have b1 : f 1 ≤ 1 := hb 1
  omega

end GriggsYehConjecture
