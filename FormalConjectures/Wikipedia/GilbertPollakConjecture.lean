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
# The Gilbert–Pollak conjecture

For a finite set $P$ of points in the Euclidean plane, the Euclidean minimum spanning tree is the
shortest tree with vertex set $P$, with straight edges. A Steiner minimum tree may also use extra
points, called Steiner points. Its length is the infimum, over all finite sets $S$ of extra points,
of the length of a minimum spanning tree of $P \cup S$.

The Gilbert–Pollak conjecture says that the minimum spanning tree is at most $2/\sqrt{3}$ times as
long as the Steiner minimum tree.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Gilbert%E2%80%93Pollak_conjecture)
- [GP68] Gilbert, E. N. and Pollak, H. O., *Steiner minimal trees*. SIAM J. Appl. Math. 16 (1968),
  1-29.
- [DH92] Du, D. Z. and Hwang, F. K., *A proof of the Gilbert-Pollak conjecture on the Steiner
  ratio*. Algorithmica 7 (1992), 121-135.
- [IKMS08] Innami, N., Kim, B. H., Mashiko, Y. and Shiohama, K., *The Steiner ratio conjecture of
  Gilbert-Pollak may still be open*. Algorithmica 57 (2010), 869-872.
- [IT11] Ivanov, A. O. and Tuzhilin, A. A., *The Steiner ratio Gilbert–Pollak conjecture is still
  open*. Algorithmica 62 (2012), 630-632.
-/

@[expose] public section

open SimpleGraph

namespace GilbertPollakConjecture

/-- The total Euclidean length of the edges of a graph `T` on a finite point set `Q`. -/
noncomputable def length (Q : Finset (EuclideanSpace ℝ (Fin 2))) (T : SimpleGraph Q) : ℝ :=
  ∑ᶠ e ∈ T.edgeSet, Sym2.lift ⟨fun a b : Q ↦ dist (a : EuclideanSpace ℝ (Fin 2)) b,
    fun _ _ ↦ dist_comm _ _⟩ e

/-- The length of a Euclidean minimum spanning tree of a finite point set `Q`. -/
noncomputable def mstLength (Q : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sInf {L | ∃ T : SimpleGraph Q, T.IsTree ∧ length Q T = L}

/-- The length of a Steiner minimum tree of a finite point set `P`: the infimum, over finite sets
`S` of Steiner points, of the length of a minimum spanning tree of `P ∪ S`. -/
noncomputable def steinerLength (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sInf {L | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), mstLength (P ∪ S) = L}

/-- Sanity check: a single point has a minimum spanning tree of length $0$. -/
@[category test, AMS 5 52]
theorem mstLength_singleton (p : EuclideanSpace ℝ (Fin 2)) : mstLength {p} = 0 := by
  have hT : ∀ T : SimpleGraph ({p} : Finset (EuclideanSpace ℝ (Fin 2))), T = ⊥ := by
    intro T
    ext a b
    simp only [bot_adj, iff_false]
    intro h
    exact h.ne (Subsingleton.elim a b)
  have hset : {L | ∃ T : SimpleGraph ({p} : Finset (EuclideanSpace ℝ (Fin 2))),
      T.IsTree ∧ length {p} T = L} = {0} := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨T, -, rfl⟩
      simp [hT T, length]
    · rintro rfl
      refine ⟨⊥, ⟨?_, ?_⟩, by simp [length]⟩
      · exact connected_iff_exists_forall_reachable _ |>.mpr
          ⟨⟨p, Finset.mem_singleton_self p⟩, fun v ↦ by rw [Subsingleton.elim v _]⟩
      · exact isAcyclic_bot
  rw [mstLength, hset, csInf_singleton]

/--
**The Gilbert–Pollak conjecture** [GP68]. For every finite set $P$ of points in the Euclidean
plane, the minimum spanning tree of $P$ is at most $2/\sqrt{3}$ times as long as the Steiner
minimum tree of $P$.

Du and Hwang [DH92] published a proof, but it has a gap [IKMS08], [IT11].
-/
@[category research open, AMS 5 52]
theorem gilbert_pollak_conjecture :
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      mstLength P ≤ 2 / Real.sqrt 3 * steinerLength P := by
  sorry

/--
The constant $2/\sqrt{3}$ cannot be improved: for the vertices of an equilateral triangle with
side $1$, the minimum spanning tree has length $2$ and the Steiner minimum tree has length
$\sqrt{3}$ [GP68].
-/
@[category research solved, AMS 5 52]
theorem gilbert_pollak_conjecture.variants.equilateral_triangle
    (a b c : EuclideanSpace ℝ (Fin 2)) (hab : dist a b = 1) (hbc : dist b c = 1)
    (hca : dist c a = 1) :
    mstLength {a, b, c} = 2 ∧ steinerLength {a, b, c} = Real.sqrt 3 := by
  sorry

/--
The minimum spanning tree is at most twice as long as the Steiner minimum tree [GP68].
-/
@[category research solved, AMS 5 52]
theorem gilbert_pollak_conjecture.variants.factor_two :
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), mstLength P ≤ 2 * steinerLength P := by
  sorry

end GilbertPollakConjecture
