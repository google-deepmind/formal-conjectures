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
# Hovey's $k$-cordial tree conjecture

Let $k \ge 1$. A graph is *$k$-cordial* if its vertices can be labelled by elements of
$\mathbb{Z}/k\mathbb{Z}$ so that, giving each edge the sum (modulo $k$) of the labels of its two
endpoints,
* every label is used on either $s$ or $s + 1$ vertices, for some $s$, and
* every edge sum occurs on either $t$ or $t + 1$ edges, for some $t$.

For $k = 2$ this is Cahit's notion of a *cordial* graph, and Cahit (1987) proved that every tree is
cordial. Hovey (1991) introduced $k$-cordial labelings, proved that every tree is $k$-cordial for
$k = 3, 4, 5$, and conjectured that every tree is $k$-cordial for every $k$. The cases $k = 6$
(Driscoll, Krop and Nguyen, 2017) and $k = 7$ (Driscoll, 2019) have since been settled; the
conjecture is open for $k \ge 8$.

Taking $k$ to be the number of edges of the tree, a $k$-cordial labeling of a tree is a harmonious
labeling in the sense of Graham and Sloane, so Hovey's conjecture generalises the harmonious tree
conjecture.

*References:*
- [Weisstein, Eric W.: Cordial Graph, MathWorld](https://mathworld.wolfram.com/CordialGraph.html)
- I. Cahit, *Cordial graphs: a weaker version of graceful and harmonious graphs*, Ars Combin. 23
  (1987), 201–207.
- M. Hovey, *A-cordial graphs*, Discrete Math. 93 (1991), 183–194.
- K. Driscoll, E. Krop and M. Nguyen, *All trees are six-cordial*, Electron. J. Graph Theory Appl. 5
  (2017), 21–35.
- K. Driscoll, *All trees are seven-cordial*, [arXiv:1909.12351](https://arxiv.org/abs/1909.12351)
  (2019).
- A. Müyesser and A. Pokrovskiy, *On the Graham–Sloane harmonious labelling conjecture*,
  [arXiv:2509.05280](https://arxiv.org/abs/2509.05280) (2025).
-/

@[expose] public section

namespace HoveyCordialTree

open SimpleGraph

/-- The sum $f(u) + f(v)$ of the labels of the endpoints of an edge, as a function on
unordered pairs. -/
@[category API, AMS 5]
def edgeSum {V : Type*} {k : ℕ} (f : V → ZMod k) : Sym2 V → ZMod k :=
  Sym2.lift ⟨fun u v => f u + f v, fun u v => add_comm (f u) (f v)⟩

/-- A distribution of labels $g$ on a finite set $S$ is *balanced* if any two labels occur
equally often, up to one: every label occurs either $s$ or $s + 1$ times for some $s$. -/
@[category API, AMS 5]
def IsBalanced {α β : Type*} [DecidableEq β] (S : Finset α) (g : α → β) : Prop :=
  ∀ a b : β, (S.filter fun x => g x = a).card ≤ (S.filter fun x => g x = b).card + 1

/-- Being balanced is decidable. -/
@[category API, AMS 5]
instance decidableIsBalanced {α β : Type*} [DecidableEq β] [Fintype β] (S : Finset α) (g : α → β) :
    Decidable (IsBalanced S g) :=
  inferInstanceAs (Decidable (∀ _a _b : β, _))

/-- A graph is *$k$-cordial* if its vertices can be labelled by $\mathbb{Z}/k\mathbb{Z}$ so that
the vertex labels are balanced and the edge sums $f(u) + f(v)$ are balanced. -/
@[category API, AMS 5]
def IsKCordial {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∃ f : V → ZMod k, IsBalanced (Finset.univ : Finset V) f ∧
    IsBalanced G.edgeFinset (edgeSum f)

/--
**Hovey's $k$-cordial tree conjecture (1991).** For every $k \ge 1$, every tree is $k$-cordial.
-/
@[category research open, AMS 5]
theorem hovey_k_cordial_tree (k : ℕ) (hk : 1 ≤ k) {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) : IsKCordial T k := by
  sorry

/-- The constant labeling is balanced on any set when there is only one label. -/
@[category API, AMS 5]
theorem isBalanced_subsingleton {α β : Type*} [DecidableEq β] [Subsingleton β] (S : Finset α)
    (g : α → β) : IsBalanced S g := fun a b => by
  have hab : a = b := Subsingleton.elim a b
  rw [hab]
  omega

/-- Every graph is $1$-cordial: there is only one label in $\mathbb{Z}/1\mathbb{Z}$. -/
@[category test, AMS 5]
theorem isKCordial_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsKCordial G 1 :=
  ⟨fun _ => 0, isBalanced_subsingleton _ _, isBalanced_subsingleton _ _⟩

/-- A balanced distribution on the empty set. -/
@[category API, AMS 5]
theorem isBalanced_empty {α β : Type*} [DecidableEq β] (g : α → β) :
    IsBalanced (∅ : Finset α) g := fun _ _ => by simp

/-- The single-vertex tree is $k$-cordial for every $k$: label the vertex $0$. The vertex labels
are balanced because there is only one vertex, and there are no edges. -/
@[category test, AMS 5]
theorem isKCordial_single (k : ℕ) : IsKCordial (⊥ : SimpleGraph (Fin 1)) k := by
  refine ⟨fun _ => 0, fun _ _ => ?_, fun _ _ => ?_⟩
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · simp [SimpleGraph.edgeFinset]

/-- The path $0 - 1 - 2$. -/
def path3 : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
instance : DecidableRel path3.Adj := by unfold path3; infer_instance

/-- The path on three vertices is cordial ($2$-cordial), via the labels $0, 0, 1$. -/
@[category test, AMS 5]
theorem isKCordial_path3_two : IsKCordial path3 2 := by
  refine ⟨![0, 0, 1], ?_, ?_⟩ <;> decide

/-- The path on three vertices is $3$-cordial, via the labels $0, 1, 2$. -/
@[category test, AMS 5]
theorem isKCordial_path3_three : IsKCordial path3 3 := by
  refine ⟨![0, 1, 2], ?_, ?_⟩ <;> decide

/-- The star with centre $0$ and leaves $1, 2, 3$. -/
def star4 : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3)}
instance : DecidableRel star4.Adj := by unfold star4; infer_instance

/-- The star on four vertices is cordial ($2$-cordial), via the labels $0, 0, 1, 1$. -/
@[category test, AMS 5]
theorem isKCordial_star4_two : IsKCordial star4 2 := by
  refine ⟨![0, 0, 1, 1], ?_, ?_⟩ <;> decide

/-- The star on four vertices is $5$-cordial, via the labels $0, 1, 2, 3$. -/
@[category test, AMS 5]
theorem isKCordial_star4_five : IsKCordial star4 5 := by
  refine ⟨![0, 1, 2, 3], ?_, ?_⟩ <;> decide

end HoveyCordialTree
