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
# Woodall's conjecture

A directed cut (dicut) of a digraph is the set of arcs leaving a nonempty proper vertex set $X$
that no arc enters, and a dijoin is a set of arcs meeting every dicut. Woodall conjectured that if
every dicut has at least $k$ arcs, then there are $k$ pairwise disjoint dijoins [Wo78]. The dual
statement, with the roles of dicuts and dijoins exchanged, is the Lucchesi–Younger theorem
[LY78]. The version with capacities, due to Edmonds and Giles, is false [Sc80].

Woodall's conjecture is open [CLR25]. It holds for $k = 2$, for source-sink connected digraphs
[Sc82], [FY87] and for digraphs whose underlying graph is series-parallel [LW01]. Cornuéjols, Liu
and Ravi proved that there are always $\lfloor k/6 \rfloor$ disjoint dijoins [CLR25], which
settles the weaker conjecture on the Open Problem Garden page. The planar dual on the same page
(disjoint feedback arc sets in planar digraphs) is not formalized here.

The literature allows parallel arcs, while `Digraph V` has at most one arc from `u` to `v`.
The two versions of the conjecture are equivalent: subdividing every arc $a = (u, v)$ into
$(u, w_a)$ and $(w_a, v)$ gives a digraph without parallel arcs each of whose dicuts projects to
a dicut of the original digraph of the same size, since exactly one half of each crossing arc
crosses.
For a dicut of the original digraph with shore $X$, adding to $X$ the vertices $w_a$ of the arcs
$a$ with tail in $X$ gives a dicut of the subdivision made of second halves only, so the second
halves in disjoint dijoins of the subdivision give disjoint dijoins of the original digraph.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/woodalls_conjecture)
* [Wo78] Woodall, D. R. (1978). "Menger and König systems." *Theory and Applications of Graphs*,
  Lecture Notes in Math. 642, Springer, pp. 620--635.
* [LY78] Lucchesi, C. L., Younger, D. H. (1978). "A minimax theorem for directed graphs."
  *J. London Math. Soc. (2)* 17, pp. 369--374.
* [Sc80] Schrijver, A. (1980). "A counterexample to a conjecture of Edmonds and Giles."
  *Discrete Math.* 32, pp. 213--214.
* [Sc82] Schrijver, A. (1982). "Min-max relations for directed graphs." *Ann. Discrete Math.* 16,
  pp. 261--280.
* [FY87] Feofiloff, P., Younger, D. H. (1987). "Directed cut transversal packing for source-sink
  connected graphs." *Combinatorica* 7, pp. 255--263.
* [LW01] Lee, O., Wakabayashi, Y. (2001). "Note on a min-max conjecture of Woodall."
  *J. Graph Theory* 38, pp. 36--41.
* [CEKSS16] Chudnovsky, M., Edwards, K., Kim, R., Scott, A., Seymour, P. (2016). "Disjoint
  dijoins." *J. Combin. Theory Ser. B* 120, pp. 18--35.
  [arXiv:1412.1415](https://arxiv.org/abs/1412.1415)
* [ACZ23] Abdi, A., Cornuéjols, G., Zlatin, M. (2023). "On packing dijoins in digraphs and
  weighted digraphs." *SIAM J. Discrete Math.* 37, pp. 2417--2461.
  [arXiv:2202.00392](https://arxiv.org/abs/2202.00392)
* [CLR25] Cornuéjols, G., Liu, S., Ravi, R. (2025). "Approximately packing dijoins via
  nowhere-zero flows." *Combinatorica* 45. [arXiv:2311.04337](https://arxiv.org/abs/2311.04337)
-/

@[expose] public section

open Function

namespace WoodallConjecture

variable {V : Type*}

/-- `X` is the shore of a directed cut of `G`: a nonempty proper vertex set that no arc enters.
The dicut itself is `outArcs G X`. -/
def IsDicutShore (G : Digraph V) (X : Set V) : Prop :=
  X.Nonempty ∧ Xᶜ.Nonempty ∧ ∀ u v, G.Adj u v → v ∈ X → u ∈ X

/-- The arcs of `G` leaving `X`. -/
def outArcs (G : Digraph V) (X : Set V) : Set (V × V) :=
  {e | G.Adj e.1 e.2 ∧ e.1 ∈ X ∧ e.2 ∉ X}

/-- A dijoin of `G`: a set of arcs of `G` meeting every directed cut. -/
def IsDijoin (G : Digraph V) (J : Set (V × V)) : Prop :=
  (∀ e ∈ J, G.Adj e.1 e.2) ∧ ∀ X, IsDicutShore G X → (J ∩ outArcs G X).Nonempty

@[category API, AMS 5]
theorem mem_outArcs {G : Digraph V} {X : Set V} {e : V × V} :
    e ∈ outArcs G X ↔ G.Adj e.1 e.2 ∧ e.1 ∈ X ∧ e.2 ∉ X := Iff.rfl

/-- The set of all arcs is a dijoin exactly when every directed cut is nonempty. -/
@[category API, AMS 5]
theorem isDijoin_arcs_iff {G : Digraph V} :
    IsDijoin G {e | G.Adj e.1 e.2} ↔ ∀ X, IsDicutShore G X → (outArcs G X).Nonempty := by
  refine ⟨fun h X hX => (h.2 X hX).mono Set.inter_subset_right, fun h => ⟨fun _ he => he, ?_⟩⟩
  intro X hX
  obtain ⟨e, he⟩ := h X hX
  exact ⟨e, he.1, he⟩

/--
**Woodall's conjecture.** If every directed cut of a finite digraph has at least $k$ arcs, then
there are $k$ pairwise disjoint dijoins [Wo78].
-/
@[category research open, AMS 5]
theorem woodall_conjecture :
    ∀ {V : Type} [Fintype V] (G : Digraph V) (k : ℕ),
      (∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) →
      ∃ J : Fin k → Set (V × V), (∀ i, IsDijoin G (J i)) ∧ Pairwise (Disjoint on J) := by
  sorry

/-- The case $k = 2$: if every directed cut has at least two arcs, there are two disjoint
dijoins [CLR25, Corollary 2]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000033"]
theorem woodall_conjecture.variants.two {V : Type} [Fintype V] (G : Digraph V)
    (h : ∀ X, IsDicutShore G X → 2 ≤ (outArcs G X).ncard) :
    ∃ J₁ J₂ : Set (V × V), IsDijoin G J₁ ∧ IsDijoin G J₂ ∧ Disjoint J₁ J₂ := by
  sorry

/-- If every directed cut has at least $k$ arcs, there are $\lfloor k/6 \rfloor$ pairwise disjoint
dijoins [CLR25, Theorem 1]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000016"]
theorem woodall_conjecture.variants.div_six {V : Type} [Fintype V] (G : Digraph V) (k : ℕ)
    (h : ∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) :
    ∃ J : Fin (k / 6) → Set (V × V), (∀ i, IsDijoin G (J i)) ∧ Pairwise (Disjoint on J) := by
  sorry

/-- The weaker conjecture on the Open Problem Garden page: there is a $k$ such that every finite
digraph whose directed cuts all have at least $k$ arcs has three pairwise disjoint dijoins. By
[CLR25, Theorem 1] one can take $k = 18$. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000016"]
theorem woodall_conjecture.variants.three_dijoins :
    ∃ k : ℕ, ∀ {V : Type} [Fintype V] (G : Digraph V),
      (∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) →
      ∃ J : Fin 3 → Set (V × V), (∀ i, IsDijoin G (J i)) ∧ Pairwise (Disjoint on J) := by
  sorry

/-- If every directed cut has at least $k \ge 1$ arcs, the arcs contain a dijoin and a disjoint
set of arcs meeting every directed cut in at least $k - 1$ arcs [ACZ23]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000033"]
theorem woodall_conjecture.variants.dijoin_and_sub_one {V : Type} [Fintype V] (G : Digraph V)
    (k : ℕ) (hk : 1 ≤ k) (h : ∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) :
    ∃ J₁ J₂ : Set (V × V), Disjoint J₁ J₂ ∧ IsDijoin G J₁ ∧ (∀ e ∈ J₂, G.Adj e.1 e.2) ∧
      ∀ X, IsDicutShore G X → k - 1 ≤ (J₂ ∩ outArcs G X).ncard := by
  sorry

/-- Woodall's conjecture holds for acyclic digraphs in which every source reaches every sink by a
directed path [Sc82], [FY87]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000018"]
theorem woodall_conjecture.variants.source_sink_connected {V : Type} [Fintype V]
    (G : Digraph V) (hacyc : ∀ v, ¬ Relation.TransGen G.Adj v v)
    (hst : ∀ s t, (∀ u, ¬ G.Adj u s) → (∀ u, ¬ G.Adj t u) → Relation.ReflTransGen G.Adj s t)
    (k : ℕ) (h : ∀ X, IsDicutShore G X → k ≤ (outArcs G X).ncard) :
    ∃ J : Fin k → Set (V × V), (∀ i, IsDijoin G (J i)) ∧ Pairwise (Disjoint on J) := by
  sorry

/-- **The Edmonds–Giles conjecture is false.** There is a digraph with a set $S$ of arcs meeting
every directed cut in at least two arcs such that $S$ does not contain two disjoint dijoins
[Sc80]; see also [CEKSS16]. Schrijver's example has no parallel arcs after subdividing each arc
and putting both halves of each arc of $S$ into the new set. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000154"]
theorem woodall_conjecture.variants.edmonds_giles_false :
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (S : Set (V × V)),
      (∀ e ∈ S, G.Adj e.1 e.2) ∧ (∀ X, IsDicutShore G X → 2 ≤ (S ∩ outArcs G X).ncard) ∧
      ¬ ∃ J₁ J₂ : Set (V × V), J₁ ⊆ S ∧ J₂ ⊆ S ∧ Disjoint J₁ J₂ ∧ IsDijoin G J₁ ∧
        IsDijoin G J₂ := by
  sorry

/-- **The Lucchesi–Younger theorem.** If every dijoin of a finite digraph has at least $k$ arcs,
then there are $k$ directed cuts with pairwise disjoint arc sets [LY78]. If the digraph is not
weakly connected there is no dijoin, and the conclusion holds by repeating an empty dicut. -/
@[category research solved, AMS 5]
theorem woodall_conjecture.variants.lucchesi_younger {V : Type} [Fintype V] (G : Digraph V)
    (k : ℕ) (h : ∀ J, IsDijoin G J → k ≤ J.ncard) :
    ∃ X : Fin k → Set V, (∀ i, IsDicutShore G (X i)) ∧
      Pairwise (Disjoint on fun i ↦ outArcs G (X i)) := by
  sorry

end WoodallConjecture
