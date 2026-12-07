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
# Written on the Wall II - Conjecture 133

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture133

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- A (possibly chorded) four-cycle on four distinct vertices. -/
abbrev HasC4 (G : SimpleGraph α) : Prop :=
  ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

/--
WOWII [Conjecture 133](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/):

For a simple connected graph $G$,
$\operatorname{path}(G) \ge \operatorname{rad}(G) +
(\mathrm{avg}_v\, l(v))^{cC_4(G)}$,
where $\operatorname{path}(G)$ is the path number of the graph (number of vertices of a largest induced path),
$\operatorname{rad}(G)$ is the radius (minimum eccentricity, as a natural number),
$\mathrm{avg}_v\, l(v) = l(G)$ is the average independence number of vertex
neighbourhoods, and $cC_4(G)$ is the $C_4$-free characteristic function
(1 if $G$ is $C_4$-free, not necessarily induced, and 0 otherwise).
-/
@[category research open, AMS 5]
theorem conjecture133 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let rad := G.radius.toNat
    let hasC4 := HasC4 G
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  sorry

omit [Nontrivial α] in
/-- Conjecture 133 holds whenever the graph contains a four-cycle: its exponent is zero. -/
@[category research solved, AMS 5]
theorem conjecture133.variants.hasC4 (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hc : HasC4 G) :
    (G.radius.toNat : ℝ) + l G ^ (if HasC4 G then (0 : ℕ) else 1) ≤ (path G : ℝ) := by
  simp only [hc, ↓reduceIte, pow_zero]
  exact_mod_cast G.radius_succ_le_path h

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
/-- The Petersen graph is a sharp example in the four-cycle-free branch. -/
@[category test, AMS 5]
theorem conjecture133.variants.petersen_tight :
    ¬ HasC4 petersenGraph ∧ petersenGraph.radius.toNat = 2 ∧
      l petersenGraph = 3 ∧ path petersenGraph = 5 ∧
      (petersenGraph.radius.toNat : ℝ) + l petersenGraph = (path petersenGraph : ℝ) := by
  have hcommon : ∀ u v : PetersenVertex, u ≠ v →
      ∀ b, petersenGraph.Adj u b → petersenGraph.Adj v b →
      ∀ d, petersenGraph.Adj u d → petersenGraph.Adj v d → b = d := by decide +kernel
  have hc : ¬ HasC4 petersenGraph := by
    rintro ⟨a, b, c, d, _, hac, _, _, hbd, _, hab, hbc, hcd, hda⟩
    exact hbd (hcommon a c hac b hab hbc.symm d hda.symm hcd)
  have hr : petersenGraph.radius.toNat = 2 := by
    rw [radius_eq_computable petersenGraph (by decide)]
    change computable_radius petersenGraph = 2
    decide +kernel
  have hl : l petersenGraph = 3 := by
    have hlocal (v : PetersenVertex) : indepNeighborsCard petersenGraph v = 3 := by
      unfold indepNeighborsCard
      rw [indep_num_eq_computable]
      revert v
      decide +kernel
    norm_num [l, averageIndepNeighbors, indepNeighbors, hlocal, Nat.choose_two_right]
  have hpath : path petersenGraph = 5 := by
    apply Nat.le_antisymm
    · apply path_le_of_not_exists_inducedPath_succ
      rintro ⟨f, hinj, hadj⟩
      -- Test successive extensions. Rejecting a failed prefix immediately avoids
      -- enumerating every function from six indices to ten vertices.
      have noSix : ∀ a b : PetersenVertex, petersenGraph.Adj a b →
          ∀ c, petersenGraph.Adj b c → a ≠ c →
          ∀ d, petersenGraph.Adj c d → b ≠ d →
          ∀ e, petersenGraph.Adj d e → c ≠ e → ¬ petersenGraph.Adj a e →
          ∀ g, petersenGraph.Adj e g → d ≠ g → a ≠ g →
          ¬ petersenGraph.Adj a g → ¬ petersenGraph.Adj b g → False := by decide +kernel
      have edge (i j : Fin 6) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :=
        (hadj i j).2 h
      have nonedge (i j : Fin 6) (h : ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val)) :
          ¬ petersenGraph.Adj (f i) (f j) := fun ha ↦ h ((hadj i j).1 ha)
      have diff (i j : Fin 6) (h : i ≠ j) : f i ≠ f j := fun he ↦ h (hinj he)
      exact noSix (f 0) (f 1) (edge 0 1 (by decide)) (f 2) (edge 1 2 (by decide))
        (diff 0 2 (by decide)) (f 3) (edge 2 3 (by decide)) (diff 1 3 (by decide))
        (f 4) (edge 3 4 (by decide)) (diff 2 4 (by decide)) (nonedge 0 4 (by decide))
        (f 5) (edge 4 5 (by decide)) (diff 3 5 (by decide)) (diff 0 5 (by decide))
        (nonedge 0 5 (by decide)) (nonedge 1 5 (by decide))
    · let vertices : List PetersenVertex :=
        [⟨{0, 1}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{0, 4}, by decide⟩,
         ⟨{1, 2}, by decide⟩, ⟨{0, 3}, by decide⟩]
      have hp : petersenGraph.isInducedPath vertices := by
        constructor <;> decide +kernel
      exact length_le_path_of_isInducedPath petersenGraph vertices hp
  exact ⟨hc, hr, hl, hpath, by rw [hr, hl, hpath]; norm_num⟩

-- Sanity checks

/-- The `path G` invariant is nonneg. -/
@[category test, AMS 5]
example (G : SimpleGraph (Fin 3)) : 0 ≤ (path G : ℝ) := Nat.cast_nonneg _

/-- `radius` toNat is nonneg. -/
@[category test, AMS 5]
example (G : SimpleGraph (Fin 3)) : 0 ≤ G.radius.toNat := Nat.zero_le _

end WrittenOnTheWallII.GraphConjecture133
