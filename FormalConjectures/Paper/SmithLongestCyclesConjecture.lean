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
# Smith's conjecture on intersections of longest cycles (1984)

*References:*
* [Gr84] Grötschel, M. (1984). "On intersections of longest cycles." In *Graph Theory and
  Combinatorics* (Cambridge, 1983), Academic Press, London, pp. 171–189.
* [CFG98] Chen, G., Faudree, R. J. and Gould, R. J. (1998). "Intersections of longest cycles
  in $k$-connected graphs." *J. Combin. Theory Ser. B* 72 (1), pp. 143–149.
* [ST95] Stewart, I. A. and Thompson, B. (1995). "On the intersections of longest cycles in a
  graph." *Experimental Mathematics* 4, pp. 41–46. [EMIS](https://emis.de/ft/51999)
* [arXiv:2611.07145](https://arxiv.org/abs/2611.07145) (Introduction).

Attributed to Scott Smith by Grötschel [Gr84], the conjecture asserts that in any finite
$k$-connected graph ($k \ge 2$), any two longest cycles share at least $k$ vertices. It is
known for all $2 \le k \le 8$ (see [Gr84], [CFG98], [ST95]) and remains open for $k \ge 9$.
-/

@[expose] public section

open SimpleGraph

namespace SmithLongestCyclesConjecture

variable {V : Type*}

/-- A closed walk `p` in `G` is a **longest cycle** if it is a cycle and no cycle in `G` has
strictly greater length. -/
def IsLongestCycle (G : SimpleGraph V) {u : V} (p : G.Walk u u) : Prop :=
  p.IsCycle ∧ ∀ (v : V) (q : G.Walk v v), q.IsCycle → q.length ≤ p.length

/--
**Smith's conjecture on intersections of longest cycles (1984).**

In every finite $k$-connected simple graph $G$ with $k \ge 2$, any two longest cycles share at
least $k$ vertices.
-/
@[category research open, AMS 5]
theorem smith_longest_cycles_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
      2 ≤ k → G.IsKConnected k →
      ∀ {u₁ u₂ : V} (p₁ : G.Walk u₁ u₁) (p₂ : G.Walk u₂ u₂),
        IsLongestCycle G p₁ → IsLongestCycle G p₂ →
        k ≤ (p₁.support.toFinset ∩ p₂.support.toFinset).card := by
  sorry

/-- The number of distinct vertices of a cycle equals its length. -/
@[category API, AMS 5]
theorem cycle_support_card_eq_length [DecidableEq V] {G : SimpleGraph V}
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    p.support.toFinset.card = p.length := by
  cases p with
  | nil => exact absurd Walk.Nil.nil hp.not_nil
  | @cons _ v _ hadj q =>
    have htail : (Walk.cons hadj q).support.tail = q.support := rfl
    have hmem : u ∈ q.support := Walk.end_mem_support q
    have hfin : (Walk.cons hadj q).support.toFinset = q.support.toFinset := by
      ext x
      simp only [Walk.support_cons, List.mem_toFinset, List.mem_cons]
      exact ⟨fun h => h.elim (fun hx => hx ▸ hmem) id, Or.inr⟩
    rw [hfin, List.toFinset_card_of_nodup (htail ▸ hp.support_nodup), Walk.length_support,
      Walk.length_cons]

/-- Every cycle in a finite graph has length at most the number of vertices. -/
@[category API, AMS 5]
theorem cycle_length_le_card [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    p.length ≤ Fintype.card V := by
  rw [← cycle_support_card_eq_length hp]
  exact Finset.card_le_univ _

/-- Any Hamiltonian cycle (a cycle of length `|V|`) is a longest cycle. -/
@[category test, AMS 5]
theorem isLongestCycle_of_length_eq_card [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) (hlen : p.length = Fintype.card V) :
    IsLongestCycle G p :=
  ⟨hp, fun _ _ hq => hlen ▸ cycle_length_le_card hq⟩

/-- Smith's conjecture holds whenever both longest cycles are Hamiltonian. -/
@[category test, AMS 5]
theorem smith_conjecture_of_hamiltonian [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hconn : G.IsKConnected k)
    {u₁ u₂ : V} {p₁ : G.Walk u₁ u₁} {p₂ : G.Walk u₂ u₂}
    (hp₁ : p₁.IsCycle) (hp₂ : p₂.IsCycle)
    (hl₁ : p₁.length = Fintype.card V) (hl₂ : p₂.length = Fintype.card V) :
    k ≤ (p₁.support.toFinset ∩ p₂.support.toFinset).card := by
  have hs₁ : p₁.support.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [cycle_support_card_eq_length hp₁, hl₁])
  have hs₂ : p₂.support.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [cycle_support_card_eq_length hp₂, hl₂])
  rw [hs₁, hs₂, Finset.inter_univ, Finset.card_univ]
  exact le_of_lt hconn.1

end SmithLongestCyclesConjecture
