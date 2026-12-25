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
# Heesch's problem

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Heesch%27s_problem)
- [He68] H. Heesch, *Reguläres Parkettierungsproblem*, Westdeutscher Verlag, Köln und Opladen
  (1968).
- [Ma04] C. Mann, *Heesch's tiling problem*, Amer. Math. Monthly **111** (2004), 509–517.
- [Ba21] B. Bašić, *A figure with Heesch number 6: pushing a two-decade-old boundary*,
  Math. Intelligencer **43** (2021), 50–53.
-/

@[expose] public section

namespace HeeschProblem

/-- The Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A subset of $\mathbb{R}^2$ is a closed topological disk if it is homeomorphic to the closed
unit disk. -/
def IsTopologicalDisk (T : Set Plane) : Prop :=
  Nonempty (T ≃ₜ Metric.closedBall (0 : Plane) 1)

/-- The union of a finite patch of congruent copies of a tile $T$. -/
def patchUnion (T : Set Plane) (P : Finset (Plane ≃ᵢ Plane)) : Set Plane :=
  ⋃ φ ∈ P, φ '' T

/-- A finite patch of congruent copies of $T$ is interior-disjoint if distinct copies have disjoint
interiors. -/
def PatchDisjoint (T : Set Plane) (P : Finset (Plane ≃ᵢ Plane)) : Prop :=
  (P : Set (Plane ≃ᵢ Plane)).Pairwise fun φ ψ ↦
    Disjoint (interior (φ '' T)) (interior (ψ '' T))

/-- A tile $T \subseteq \mathbb{R}^2$ admits a $k$-corona if there is a nested chain of finite
interior-disjoint patches $P_0 \subseteq P_1 \subseteq \dots \subseteq P_k$ of congruent copies
of $T$, starting from $P_0 = \{\mathrm{id}\}$, such that each layer $P_{i+1} \setminus P_i$
consists of tiles meeting $P_i$ and completely surrounds $P_i$ (the union of $P_i$ lies in the
interior of the union of $P_{i+1}$). -/
def HasCorona (T : Set Plane) (k : ℕ) : Prop :=
  ∃ P : Fin (k + 1) → Finset (Plane ≃ᵢ Plane),
    P 0 = {IsometryEquiv.refl Plane} ∧
    (∀ i : Fin (k + 1), PatchDisjoint T (P i)) ∧
    (∀ i : Fin k, P i.castSucc ⊆ P i.succ) ∧
    (∀ i : Fin k, ∀ φ ∈ P i.succ, φ ∉ P i.castSucc →
      (φ '' T ∩ patchUnion T (P i.castSucc)).Nonempty) ∧
    (∀ i : Fin k, patchUnion T (P i.castSucc) ⊆ interior (patchUnion T (P i.succ)))

/-- A tile $T \subseteq \mathbb{R}^2$ tiles the plane if there is a family of pairwise
interior-disjoint congruent copies of $T$ whose union is all of $\mathbb{R}^2$. -/
def TilesPlane (T : Set Plane) : Prop :=
  ∃ (ι : Type) (f : ι → (Plane ≃ᵢ Plane)),
    Pairwise (fun i j ↦ Disjoint (interior (f i '' T)) (interior (f j '' T))) ∧
    ⋃ i, f i '' T = Set.univ

/-- **Heesch's problem** (boundedness of finite Heesch numbers):
Is there a uniform bound $M \in \mathbb{N}$ such that every closed topological disk
$T \subseteq \mathbb{R}^2$ admitting an $M$-corona actually tiles the entire plane?

Equivalently, is the set of finite Heesch numbers of planar topological disks bounded?
The largest known finite Heesch number is $6$ (Bašić 2021). -/
@[category research open, question, AMS 5 52]
theorem heesch_problem :
    ∃ M : ℕ, ∀ T : Set Plane, IsTopologicalDisk T → HasCorona T M → TilesPlane T := by
  sorry

/-- **Heesch's problem** (realizability of all natural numbers):
Does every natural number $n$ occur as the exact Heesch number of some closed topological disk
$T \subseteq \mathbb{R}^2$, i.e., a disk admitting an $n$-corona but no $(n + 1)$-corona? -/
@[category research open, question, AMS 5 52]
theorem heesch_problem_all_nat :
    ∀ n : ℕ, ∃ T : Set Plane, IsTopologicalDisk T ∧ HasCorona T n ∧ ¬ HasCorona T (n + 1) := by
  sorry

/-- Every planar tile admits a $0$-corona (consisting solely of the tile itself). -/
@[category test, AMS 5 52]
theorem hasCorona_zero (T : Set Plane) : HasCorona T 0 := by
  refine ⟨fun _ ↦ {IsometryEquiv.refl Plane}, rfl, ?_, ?_, ?_, ?_⟩
  · intro _
    simp [PatchDisjoint]
  · intro i; exact i.elim0
  · intro i; exact i.elim0
  · intro i; exact i.elim0

/-- Admitting a $k$-corona is downward closed in $k$: if $T$ admits a $k$-corona and $m \le k$,
then $T$ admits an $m$-corona. -/
@[category test, AMS 5 52]
theorem hasCorona_mono {T : Set Plane} {m k : ℕ} (hmk : m ≤ k) (h : HasCorona T k) :
    HasCorona T m := by
  rcases h with ⟨P, hP0, hdisj, hsub, htouch, hint⟩
  let e : Fin (m + 1) → Fin (k + 1) := fun i ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hmk 1)⟩
  refine ⟨fun i ↦ P (e i), hP0, fun i ↦ hdisj (e i), ?_, ?_, ?_⟩
  · intro i
    exact hsub ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmk⟩
  · intro i
    exact htouch ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmk⟩
  · intro i
    exact hint ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmk⟩

/-- Tiling the plane is invariant under isometries of $\mathbb{R}^2$. -/
@[category test, AMS 5 52]
theorem tilesPlane_isometry {T : Set Plane} (ψ : Plane ≃ᵢ Plane) (h : TilesPlane T) :
    TilesPlane (ψ '' T) := by
  rcases h with ⟨ι, f, hdisj, hunion⟩
  refine ⟨ι, fun i ↦ ψ.symm.trans (f i), ?_, ?_⟩
  · intro i j hij
    have h1 : (ψ.symm.trans (f i)) '' (ψ '' T) = f i '' T := by
      ext x; simp [IsometryEquiv.trans_apply]
    have h2 : (ψ.symm.trans (f j)) '' (ψ '' T) = f j '' T := by
      ext x; simp [IsometryEquiv.trans_apply]
    rw [h1, h2]
    exact hdisj hij
  · convert hunion using 1
    ext x
    simp [IsometryEquiv.trans_apply]

/-- The closed unit disk is a topological disk. -/
@[category test, AMS 5 52]
theorem isTopologicalDisk_closedBall :
    IsTopologicalDisk (Metric.closedBall (0 : Plane) 1) :=
  ⟨Homeomorph.refl _⟩

/-- The closed unit square $[0, 1]^2 \subseteq \mathbb{R}^2$. -/
def unitSquare : Set Plane :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}

/-- The closed unit square tiles the plane $\mathbb{R}^2$ by integer translations. -/
@[category test, AMS 5 52]
theorem unitSquare_tilesPlane : TilesPlane unitSquare := by
  sorry

end HeeschProblem
