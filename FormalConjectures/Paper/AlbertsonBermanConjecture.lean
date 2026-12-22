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
# The Albertson–Berman conjecture

Albertson and Berman [AlBe79] conjectured that every finite planar graph on $n$ vertices contains
an induced forest on at least $n / 2$ vertices (equivalently, at least $\lceil n / 2 \rceil$
vertices). Because every forest is $2$-colorable, a proof of this conjecture would yield a
computer-free proof that every planar graph on $n$ vertices has an independent set of size at
least $n / 4$ (a consequence of the Four Color Theorem).

Borodin [Bo79] proved that every planar graph admits an acyclic $5$-coloring, which implies that
every $n$-vertex planar graph contains an induced forest of size at least $2n / 5$. The bound
$n / 2$ is sharp, as demonstrated by the complete graph $K_4$ (and disjoint unions of copies of
$K_4$).

Planarity is formalized via Wagner's theorem (1937): a finite simple graph is planar if and only if
it contains neither $K_5$ nor $K_{3,3}$ as a graph minor.

*References:*
* [AlBe79] M. O. Albertson and D. M. Berman, *A conjecture on planar graphs*, in: J. A. Bondy and
  U. S. R. Murty (eds.), *Graph Theory and Related Topics*, Academic Press, New York (1979),
  p. 357.
* [Bo79] O. V. Borodin, *On acyclic colorings of planar graphs*, Discrete Math. 25 (1979),
  no. 3, 211–236. [doi:10.1016/0012-365X(79)90077-3](https://doi.org/10.1016/0012-365X(79)90077-3)
* [MathWorld](https://mathworld.wolfram.com/Albertson-BermanConjecture.html)
-/

@[expose] public section

open SimpleGraph

namespace AlbertsonBermanConjecture

/--
A graph $H$ on vertex type $W$ is a **graph minor** of a graph $G$ on vertex type $V$ if there is
a family of pairwise disjoint, nonempty vertex subsets (branch sets) $B : W \to \operatorname{Set} V$,
each inducing a connected subgraph of $G$, such that every edge of $H$ corresponds to at least one
edge of $G$ between the corresponding branch sets.
-/
def HasMinor {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ B : W → Set V,
    (∀ w, (B w).Nonempty) ∧
    (∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (B w₁) (B w₂)) ∧
    (∀ w, (G.induce (B w)).Connected) ∧
    (∀ w₁ w₂, H.Adj w₁ w₂ → ∃ u ∈ B w₁, ∃ v ∈ B w₂, G.Adj u v)

/--
By Wagner's theorem (1937), a finite simple graph $G$ is **planar** if and only if it contains
neither $K_5$ nor $K_{3,3}$ as a graph minor.
-/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ HasMinor G (⊤ : SimpleGraph (Fin 5)) ∧
  ¬ HasMinor G (completeBipartiteGraph (Fin 3) (Fin 3))

/--
**Albertson–Berman Conjecture** [AlBe79]: Every finite planar graph on $n$ vertices contains an
induced forest on at least $n / 2$ vertices (equivalently, $2 |S| \ge n$).
-/
@[category research open, AMS 5]
theorem albertson_berman_conjecture {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : IsPlanar G) :
    ∃ S : Finset V, Fintype.card V ≤ 2 * S.card ∧ (G.induce (S : Set V)).IsAcyclic := by
  sorry

/--
A finite graph on fewer vertices than $H$ cannot contain $H$ as a minor, because the branch sets
are nonempty and pairwise disjoint.
-/
@[category test, AMS 5]
theorem not_hasMinor_of_card_lt {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (h : Fintype.card V < Fintype.card W) :
    ¬ HasMinor G H := by
  rintro ⟨B, hne, hdisj, -, -⟩
  choose f hf using hne
  have hinj : Function.Injective f := by
    intro w₁ w₂ heq
    by_contra hne_w
    exact Set.disjoint_left.mp (hdisj w₁ w₂ hne_w) (hf w₁) (heq ▸ hf w₂)
  exact absurd (Fintype.card_le_of_injective f hinj) (not_le.mpr h)

/-- Every simple graph on at most $4$ vertices is planar. -/
@[category test, AMS 5]
theorem isPlanar_of_card_le_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V ≤ 4) : IsPlanar G := by
  refine ⟨not_hasMinor_of_card_lt G _ ?_, not_hasMinor_of_card_lt G _ ?_⟩
  · simpa using Nat.lt_of_le_of_lt h (by decide : 4 < 5)
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega

/-- Every finite forest trivially satisfies the Albertson–Berman bound by taking all vertices. -/
@[category test, AMS 5]
theorem albertson_berman_of_isAcyclic {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) :
    ∃ S : Finset V, Fintype.card V ≤ 2 * S.card ∧ (G.induce (S : Set V)).IsAcyclic := by
  refine ⟨Finset.univ, ?_, ?_⟩
  · simp only [Finset.card_univ]
    omega
  · intro v p hp
    have hmap : (p.map (Embedding.induce (G := G) ((Finset.univ : Finset V) : Set V)).toHom).IsCycle :=
      hp.map (Embedding.induce (G := G) ((Finset.univ : Finset V) : Set V)).injective
    exact hG _ hmap

/-- The complete graph $K_4$ is planar and satisfies the Albertson–Berman bound with $|S| = 2$. -/
@[category test, AMS 5]
theorem albertson_berman_complete_four :
    IsPlanar (⊤ : SimpleGraph (Fin 4)) ∧
    ∃ S : Finset (Fin 4), Fintype.card (Fin 4) ≤ 2 * S.card ∧
      ((⊤ : SimpleGraph (Fin 4)).induce (S : Set (Fin 4))).IsAcyclic := by
  refine ⟨isPlanar_of_card_le_four _ (by simp), {0, 1}, by decide, ?_⟩
  intro v p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hcard : p.length ≤ 2 := by
    simpa [Walk.length_support] using hp.support_nodup.length_le_card
  omega

/--
Sharpness of the Albertson–Berman bound on $K_4$: no subset of $3$ or more vertices of $K_4$
induces an acyclic subgraph, because any $3$ distinct vertices form a triangle.
-/
@[category test, AMS 5]
theorem complete_four_tight (S : Finset (Fin 4)) (hS : 3 ≤ S.card) :
    ¬ ((⊤ : SimpleGraph (Fin 4)).induce (S : Set (Fin 4))).IsAcyclic := by
  intro hacyc
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have h2 : 0 < (S.erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb'⟩ := Finset.card_pos.mp h2
    have hba : b ≠ a := (Finset.mem_erase.mp hb').1
    have hb : b ∈ S := (Finset.mem_erase.mp hb').2
    have h3 : 0 < ((S.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]; omega
    obtain ⟨c, hc'⟩ := Finset.card_pos.mp h3
    have hcb : c ≠ b := (Finset.mem_erase.mp hc').1
    have hc'' : c ∈ S.erase a := (Finset.mem_erase.mp hc').2
    have hca : c ≠ a := (Finset.mem_erase.mp hc'').1
    have hc : c ∈ S := (Finset.mem_erase.mp hc'').2
    exact ⟨a, ha, b, hb, c, hc, hba.symm, hca.symm, hcb.symm⟩
  let va : (S : Set (Fin 4)) := ⟨a, ha⟩
  let vb : (S : Set (Fin 4)) := ⟨b, hb⟩
  let vc : (S : Set (Fin 4)) := ⟨c, hc⟩
  let G := (⊤ : SimpleGraph (Fin 4)).induce (S : Set (Fin 4))
  have e1 : G.Adj va vb := by simp [G, va, vb, hab]
  have e2 : G.Adj vb vc := by simp [G, vb, vc, hbc]
  have e3 : G.Adj vc va := by simp [G, vc, va, hac.symm]
  let p : G.Walk va va := Walk.cons e1 (Walk.cons e2 (Walk.cons e3 Walk.nil))
  have hp : p.IsCycle := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [p, Walk.edges, va, vb, vc, hab, hac, hbc, hab.symm, hac.symm]
    · simp [p]
    · simp [p, Walk.support, va, vb, vc, hab.symm, hac.symm, hbc]
  exact hacyc p hp

end AlbertsonBermanConjecture
