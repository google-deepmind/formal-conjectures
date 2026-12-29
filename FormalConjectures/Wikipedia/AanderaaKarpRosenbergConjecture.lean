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
# Aanderaa–Karp–Rosenberg conjecture (Evasiveness conjecture)

A graph property $P$ on $n$-vertex simple graphs is *monotone* if adding edges preserves $P$,
*isomorphism-invariant* if it depends only on the isomorphism class of the graph, and *nontrivial*
if it holds for at least one graph and fails for at least one graph.

A deterministic edge-query decision tree decides $P$ by adaptively querying whether pairs of
distinct vertices are adjacent. The property $P$ is *evasive* if every such decision tree has
worst-case query depth at least $\binom{n}{2}$.

Rosenberg [Ro73] conjectured that every nontrivial monotone graph property requires $\Omega(n^2)$
queries; after Aanderaa disproved an earlier directed-graph formulation, Rivest and Vuillemin
[RV75] proved the $\Omega(n^2)$ bound for undirected graphs. The stronger *evasiveness conjecture*
(also known as the Aanderaa–Karp–Rosenberg conjecture), proposed independently by Karp and
Rosenberg, asserts that every nontrivial monotone graph property on $n$ vertices is evasive.
Kahn, Saks, and Sturtevant [KSS84] proved the conjecture whenever $n$ is a prime power (and for
$n = 6$), but the general conjecture remains open.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Aanderaa%E2%80%93Karp%E2%80%93Rosenberg_conjecture)
- [Ro73] Rosenberg, A. L., *On the time required to recognize properties of graphs: a problem*.
  SIGACT News 5 (4) (1973), 15–16.
- [RV75] Rivest, R. L. and Vuillemin, J., *A generalization and proof of the Aanderaa–Rosenberg
  conjecture*. Proc. 7th ACM Symposium on Theory of Computing (STOC 1975), 6–11.
- [KSS84] Kahn, J., Saks, M., and Sturtevant, D., *A topological approach to evasiveness*.
  Combinatorica 4 (1984), 297–306.
-/

@[expose] public section

open SimpleGraph

namespace AanderaaKarpRosenbergConjecture

/-- A property of simple graphs on `Fin n` is isomorphism-invariant if isomorphic graphs satisfy
the property simultaneously. -/
def IsGraphProperty {n : ℕ} (P : SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ ⦃G H : SimpleGraph (Fin n)⦄, Nonempty (G ≃g H) → (P G ↔ P H)

/-- A property of simple graphs on `Fin n` is monotone (increasing) if adding edges preserves it. -/
def IsMonotoneProperty {n : ℕ} (P : SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ ⦃G H : SimpleGraph (Fin n)⦄, G ≤ H → P G → P H

/-- A property of simple graphs on `Fin n` is nontrivial if some graph satisfies it and some
graph does not. -/
def IsNontrivialProperty {n : ℕ} (P : SimpleGraph (Fin n) → Prop) : Prop :=
  (∃ G, P G) ∧ (∃ G, ¬ P G)

/-- A deterministic decision tree that adaptively queries whether distinct pairs of vertices in
`Fin n` are adjacent. -/
inductive EdgeDecisionTree (n : ℕ) where
  /-- Output a Boolean answer without further queries. -/
  | leaf (ans : Bool) : EdgeDecisionTree n
  /-- Query whether `u` and `v` are adjacent, branching to `yes` or `no`. -/
  | query (u v : Fin n) (huv : u ≠ v) (yes no : EdgeDecisionTree n) : EdgeDecisionTree n

/-- Evaluate a deterministic edge-query decision tree on a simple graph `G`. -/
noncomputable def EdgeDecisionTree.eval {n : ℕ} : EdgeDecisionTree n → SimpleGraph (Fin n) → Bool
  | .leaf b, _ => b
  | .query u v _ yes no, G =>
      letI := Classical.dec (G.Adj u v)
      if G.Adj u v then yes.eval G else no.eval G

/-- The worst-case number of edge queries performed by a decision tree. -/
def EdgeDecisionTree.depth {n : ℕ} : EdgeDecisionTree n → ℕ
  | .leaf _ => 0
  | .query _ _ _ yes no => 1 + max yes.depth no.depth

/-- A decision tree computes a graph property `P` if it outputs `true` on exactly the graphs
satisfying `P`. -/
def EdgeDecisionTree.Computes {n : ℕ} (T : EdgeDecisionTree n)
    (P : SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ G : SimpleGraph (Fin n), T.eval G = true ↔ P G

/-- A graph property on `Fin n` is evasive if every deterministic edge-query decision tree
computing it has depth at least $\binom{n}{2}$. -/
def IsEvasive {n : ℕ} (P : SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ T : EdgeDecisionTree n, T.Computes P → n.choose 2 ≤ T.depth

/-- A monotone graph property is nontrivial if and only if it fails on the empty graph and holds
on the complete graph. -/
@[category test, AMS 5 68]
theorem isNontrivialProperty_iff_of_monotone {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (hmono : IsMonotoneProperty P) :
    IsNontrivialProperty P ↔ ¬ P ⊥ ∧ P ⊤ := by
  constructor
  · rintro ⟨⟨G, hG⟩, ⟨H, hH⟩⟩
    exact ⟨fun hbot => hH (hmono bot_le hbot), hmono le_top hG⟩
  · rintro ⟨hbot, htop⟩
    exact ⟨⟨⊤, htop⟩, ⟨⊥, hbot⟩⟩

/-- For $n \ge 2$, the trivial constant-true property is not evasive. -/
@[category test, AMS 5 68]
theorem not_isEvasive_const_true {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsEvasive (fun _ : SimpleGraph (Fin n) => True) := by
  intro hev
  have hcomp : (EdgeDecisionTree.leaf true : EdgeDecisionTree n).Computes (fun _ => True) := by
    intro G
    simp [EdgeDecisionTree.eval]
  have hle := hev (.leaf true) hcomp
  simp only [EdgeDecisionTree.depth] at hle
  have hpos : 0 < n.choose 2 := Nat.choose_pos hn
  omega

/-- Every nontrivial property on $2$-vertex graphs is evasive. -/
@[category test, AMS 5 68]
theorem isEvasive_of_nontrivial_two {P : SimpleGraph (Fin 2) → Prop}
    (hnontriv : IsNontrivialProperty P) : IsEvasive P := by
  intro T hT
  cases T with
  | leaf b =>
      rcases hnontriv with ⟨⟨G, hG⟩, ⟨H, hH⟩⟩
      have h1 : b = true := (hT G).mpr hG
      have h2 : b ≠ true := fun hb => hH ((hT H).mp hb)
      exact absurd h1 h2
  | query u v huv yes no =>
      simp only [EdgeDecisionTree.depth]
      have : Nat.choose 2 2 = 1 := rfl
      omega

/-- The set of unordered pairs queried along the all-`no` path of a decision tree. -/
private def EdgeDecisionTree.noPathEdges {n : ℕ} : EdgeDecisionTree n → Finset (Sym2 (Fin n))
  | .leaf _ => ∅
  | .query u v _ _ no => insert s(u, v) no.noPathEdges

@[category API, AMS 5 68]
private lemma EdgeDecisionTree.card_noPathEdges_le_depth {n : ℕ} (T : EdgeDecisionTree n) :
    T.noPathEdges.card ≤ T.depth := by
  induction T with
  | leaf _ => simp [noPathEdges, depth]
  | query u v huv yes no _ ihno =>
      simp only [noPathEdges, depth]
      calc (insert s(u, v) no.noPathEdges).card
          ≤ no.noPathEdges.card + 1 := Finset.card_insert_le _ _
        _ ≤ no.depth + 1 := by omega
        _ ≤ 1 + max yes.depth no.depth := by omega

@[category API, AMS 5 68]
private lemma EdgeDecisionTree.eval_eq_eval_bot_of_disjoint {n : ℕ} (T : EdgeDecisionTree n)
    (G : SimpleGraph (Fin n))
    (hdisj : ∀ e ∈ T.noPathEdges, e ∉ G.edgeSet) :
    T.eval G = T.eval ⊥ := by
  induction T with
  | leaf _ => rfl
  | query u v huv yes no _ ihno =>
      have huv_not_G : ¬ G.Adj u v := by
        have hmem : s(u, v) ∈ (EdgeDecisionTree.query u v huv yes no).noPathEdges :=
          Finset.mem_insert_self _ _
        simpa [SimpleGraph.mem_edgeSet] using hdisj _ hmem
      have huv_not_bot : ¬ (⊥ : SimpleGraph (Fin n)).Adj u v := by simp
      simp only [eval, huv_not_G, huv_not_bot, ↓reduceIte]
      apply ihno
      intro e he
      exact hdisj e (Finset.mem_insert_of_mem he)

/-- Sanity check: for every $n$, the property of having at least one edge is evasive. -/
@[category test, AMS 5 68]
theorem isEvasive_nonempty_graph (n : ℕ) :
    IsEvasive (fun G : SimpleGraph (Fin n) => G ≠ ⊥) := by
  intro T hT
  by_contra hlt
  push Not at hlt
  have hcard_lt : T.noPathEdges.card < (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
    have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    have hle := T.card_noPathEdges_le_depth
    omega
  have hnot_sub : ¬ (⊤ : SimpleGraph (Fin n)).edgeFinset ⊆ T.noPathEdges := fun hsub =>
    not_lt_of_ge (Finset.card_le_card hsub) hcard_lt
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨e, he_top, he_not⟩
  rcases Sym2.mk_surjective e with ⟨⟨a, b⟩, rfl⟩
  have hab : a ≠ b := by
    simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.top_adj] using he_top
  let G : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {s(a, b)}
  have hG_ne : G ≠ ⊥ := by
    intro hbot
    have hadj : G.Adj a b := by simp [G, SimpleGraph.fromEdgeSet_adj, hab]
    rw [hbot] at hadj
    exact hadj
  have hdisj : ∀ e' ∈ T.noPathEdges, e' ∉ G.edgeSet := by
    intro e' he' hmem
    have : e' = s(a, b) := by
      have hsub : G.edgeSet ⊆ {s(a, b)} := by
        simp [G, SimpleGraph.edgeSet_fromEdgeSet]
      exact hsub hmem
    rw [this] at he'
    exact he_not he'
  have heval_eq : T.eval G = T.eval ⊥ := T.eval_eq_eval_bot_of_disjoint G hdisj
  have hG_true : T.eval G = true := (hT G).mpr hG_ne
  have hbot_false : T.eval ⊥ ≠ true := fun h => ((hT ⊥).mp h) rfl
  exact hbot_false (heval_eq ▸ hG_true)

/--
**Aanderaa–Karp–Rosenberg conjecture (Evasiveness conjecture).**

Every nontrivial, monotone, isomorphism-invariant property of simple graphs on $n$ vertices is
evasive: any deterministic edge-query decision tree deciding it must make at least $\binom{n}{2}$
queries in the worst case.
-/
@[category research open, AMS 5 68]
theorem aanderaa_karp_rosenberg_conjecture (n : ℕ) (P : SimpleGraph (Fin n) → Prop)
    (hprop : IsGraphProperty P) (hmono : IsMonotoneProperty P)
    (hnontriv : IsNontrivialProperty P) :
    IsEvasive P := by
  sorry

end AanderaaKarpRosenbergConjecture
