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
# Sprouts

Sprouts is a two-player topological pencil-and-paper game invented by John Horton Conway and
Michael Paterson in 1967. Starting from $n \ge 1$ isolated spots in the plane, players take turns
drawing a simple curve between two spots (or from a spot to itself) without crossing existing curves
or passing through existing spots, and placing a new spot along the curve; no spot may have degree
exceeding $3$.

In **normal play**, the last player able to move wins. Applegate, Jacobson, and Sleator (1991)
computed outcomes up to $n = 11$ and conjectured that the first player has a winning strategy if
and only if $n \equiv 3, 4, \text{ or } 5 \pmod 6$. Lemoine and Viennot (2007, 2015) extended the
verification up to $n = 44$ (and selected higher values).

In **misère play**, the last player able to move loses. Lemoine and Viennot (2009) computed
outcomes up to $n = 17$ and conjectured that the first player wins if and only if
$n \equiv 0, 4, \text{ or } 5 \pmod 6$, except that $n = 1$ wins and $n = 4$ loses
(Conjectures 1 and 3, Figure 1).

The boundary-string representation and legal move rules formalized below follow
Lemoine and Viennot (2007, §2).

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Sprouts_(game))
- D. Applegate, G. Jacobson, and D. Sleator, *Computer analysis of sprouts*,
  Technical Report CMU-CS-91-144, Carnegie Mellon University (1991).
- J. Lemoine and S. Viennot, [*A further computer analysis of Sprouts*](https://compmath.wordpress.com/wp-content/uploads/2008/08/a_further_computer_analysis_of_sprouts.pdf),
  preprint (2007), §2; *Computer analysis of Sprouts with nimbers*, arXiv:1008.2320 (2010).
- J. Lemoine and S. Viennot, *Analysis of misère Sprouts game with reduced canonical trees*,
  arXiv:0908.4407 (2009), Conjectures 1 and 3, Figure 1.
-/

@[expose] public section

namespace Sprouts

/-- Vertex encoding along region boundaries:
- `0`: isolated 3-life spot;
- `1`: 2-life vertex (degree 1);
- `2`: lone 1-life vertex (degree 2, occurring once on a single boundary);
- `v ≥ 3`: paired 1-life vertex identifier (degree 2, occurring in two incident places). -/
abbrev Vertex := ℕ

/-- Cyclic list of boundary vertices around a single boundary component of a region. -/
abbrev Boundary := List Vertex

/-- List of boundary components bounding a single connected planar region. -/
abbrev Region := List Boundary

/-- A planar Sprouts position, represented as a list of disjoint planar regions. -/
abbrev Position := List Region

/-- Standard starting position of $n$-spot planar Sprouts: one region containing $n$ isolated
3-life spots `[0]`. -/
def startPosition (n : ℕ) : Position := [List.replicate n [0]]

/-- Paired 1-life vertex identifiers (`v ≥ 3`) appearing in a boundary. -/
def boundaryPairedVerts (b : Boundary) : List ℕ := b.filter (· ≥ 3)

/-- Paired 1-life vertex identifiers (`v ≥ 3`) appearing in a region. -/
def regionPairedVerts (r : Region) : List ℕ := r.flatMap boundaryPairedVerts

/-- Paired 1-life vertex identifiers (`v ≥ 3`) appearing anywhere in a position. -/
def pairedVerts (p : Position) : List ℕ := p.flatMap regionPairedVerts

/-- `w` is a fresh paired-vertex identifier (`w ≥ 3`) not occurring in `p`. -/
def FreshIn (w : ℕ) (p : Position) : Prop := w ≥ 3 ∧ w ∉ pairedVerts p

/-- Remove dead paired vertices from a boundary. -/
def removeDeadBoundary (dead : List ℕ) (b : Boundary) : Boundary :=
  b.filter fun v => !dead.contains v

/-- Remove dead paired vertices from every boundary of a region. -/
def removeDeadRegion (dead : List ℕ) (r : Region) : Region :=
  r.map (removeDeadBoundary dead)

/-- Remove dead paired vertices across all regions of a position. -/
def removeDead (dead : List ℕ) (p : Position) : Position :=
  p.map (removeDeadRegion dead)

/-- Order-preserving bipartition of a list into two sublists, modeling how a closed curve in a
region separates the remaining boundary components into inside and outside regions. -/
inductive Bipartition {α : Type} : List α → List α → List α → Prop where
  | nil : Bipartition [] [] []
  | left {x : α} {xs l r : List α} : Bipartition xs l r → Bipartition (x :: xs) (x :: l) r
  | right {x : α} {xs l r : List α} : Bipartition xs l r → Bipartition (x :: xs) l (x :: r)

/-- Boundary walk contribution and newly dead paired vertices for one endpoint of a Kind I
(`merge`) move connecting two distinct boundaries of the same region. -/
def walkMerge (u : Vertex) (pre suf : Boundary) (uNew : Vertex) : Boundary × List ℕ :=
  if u = 0 then ([1], [])
  else if u = 1 then (uNew :: suf ++ pre ++ [uNew], [])
  else if u = 2 then (suf ++ pre, [])
  else (suf ++ pre, [u])

/-- Kept endpoint boundary segment and newly dead paired vertices for one endpoint of a Kind IIb
(`sameSplit`) move connecting two distinct occurrences on the same boundary. -/
def splitKeep (u : Vertex) (uNew : Vertex) : Boundary × List ℕ :=
  if u = 1 then ([uNew], [])
  else if u ≥ 3 then ([], [u])
  else ([], [])

/-- Legal single-move transition relation for planar Sprouts:
- `merge`: connect vertex `u` on one boundary to vertex `v` on a distinct boundary of the same
  region, merging both boundaries with a new midpoint `c`;
- `selfLoop`: connect vertex `u ∈ {0, 1}` to itself on a boundary, splitting the region and
  bipartitioning the remaining boundary components;
- `sameSplit`: connect two distinct vertex occurrences `u` and `v` on the same boundary, splitting
  the boundary and region and bipartitioning the remaining boundary components. -/
inductive Step : Position → Position → Prop where
  | merge (rPre rSuf : Position) (bPre bMid bSuf : Region)
      (pPre pSuf qPre qSuf : Boundary) (u v c uNew vNew : Vertex)
      (hu0 : u = 0 → pPre = [] ∧ pSuf = [])
      (hv0 : v = 0 → qPre = [] ∧ qSuf = [])
      (hneq : ¬ (u ≥ 3 ∧ u = v))
      (hc : FreshIn c
        (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf))
      (huNew : FreshIn uNew
        (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf))
      (hvNew : FreshIn vNew
        (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf))
      (hcu : c ≠ uNew) (hcv : c ≠ vNew) (huv : uNew ≠ vNew) :
      Step
        (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf) :: rSuf)
        (let (walkP, deadP) := walkMerge u pPre pSuf uNew
         let (walkQ, deadQ) := walkMerge v qPre qSuf vNew
         let merged := walkP ++ [c] ++ walkQ ++ [c]
         removeDead (deadP ++ deadQ) (rPre ++ (bPre ++ bMid ++ bSuf ++ [merged]) :: rSuf))
  | selfLoop (rPre rSuf : Position) (bPre bSuf o1 o2 : Region)
      (pPre pSuf : Boundary) (u c uNew : Vertex)
      (hu : u = 0 ∨ u = 1)
      (hu0 : u = 0 → pPre = [] ∧ pSuf = [])
      (hbip : Bipartition (bPre ++ bSuf) o1 o2)
      (hc : FreshIn c (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: rSuf))
      (huNew : FreshIn uNew (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: rSuf))
      (hcu : c ≠ uNew) :
      Step
        (rPre ++ (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf) :: rSuf)
        (let b1 := if u = 0 then [uNew, c] else pSuf ++ pPre ++ [c]
         let b2 := if u = 0 then [uNew, c] else [c]
         rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf)
  | sameSplit (rPre rSuf : Position) (bPre bSuf o1 o2 : Region)
      (pPre pMid pSuf : Boundary) (u v c uNew vNew : Vertex)
      (hu0 : u ≠ 0) (hv0 : v ≠ 0)
      (hneq : ¬ (u ≥ 3 ∧ u = v))
      (hbip : Bipartition (bPre ++ bSuf) o1 o2)
      (hc : FreshIn c (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf))
      (huNew : FreshIn uNew (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf))
      (hvNew : FreshIn vNew (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf))
      (hcu : c ≠ uNew) (hcv : c ≠ vNew) (huv : uNew ≠ vNew) :
      Step
        (rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf)
        (let (uKeep, deadU) := splitKeep u uNew
         let (vKeep, deadV) := splitKeep v vNew
         let b1 := vKeep ++ pSuf ++ pPre ++ uKeep ++ [c]
         let b2 := uKeep ++ pMid ++ vKeep ++ [c]
         removeDead (deadU ++ deadV) (rPre ++ (b1 :: o1) :: (b2 :: o2) :: rSuf))

mutual
  /-- In normal play, `NormalWin p` holds iff the current player has a move to a losing position
  `q` (`NormalLoss q`). -/
  inductive NormalWin : Position → Prop where
    | step {p q : Position} : Step p q → NormalLoss q → NormalWin p

  /-- In normal play, `NormalLoss p` holds iff every legal move from `p` leads to a winning
  position `q` (`NormalWin q`). In particular, terminal positions are losing. -/
  inductive NormalLoss : Position → Prop where
    | mk {p : Position} : (∀ q, Step p q → NormalWin q) → NormalLoss p
end

mutual
  /-- In misère play, `MisereWin p` holds iff either `p` has no legal moves (terminal) or the
  current player has a move to a losing position `q` (`MisereLoss q`). -/
  inductive MisereWin : Position → Prop where
    | terminal {p : Position} : (∀ q, ¬ Step p q) → MisereWin p
    | step {p q : Position} : Step p q → MisereLoss q → MisereWin p

  /-- In misère play, `MisereLoss p` holds iff `p` has at least one legal move and every legal
  move leads to a winning position `q` (`MisereWin q`). -/
  inductive MisereLoss : Position → Prop where
    | mk {p : Position} : (∃ q, Step p q) → (∀ q, Step p q → MisereWin q) → MisereLoss p
end

/-- A position is inert if every region has at most one boundary, every boundary has at most one
vertex, and every vertex is a paired 1-life vertex (`v ≥ 3`). Such a position has no legal moves. -/
@[category API, AMS 5 91]
theorem not_step_of_inert {p : Position}
    (hp : ∀ r ∈ p, r.length ≤ 1 ∧ ∀ b ∈ r, b.length ≤ 1 ∧ ∀ v ∈ b, v ≥ 3) :
    ∀ q, ¬ Step p q := by
  intro q hstep
  cases hstep with
  | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf _ _ _ _ _ _ _ _ _ =>
    have hreg := (hp (bPre ++ (pPre ++ [_] ++ pSuf) :: bMid ++ (qPre ++ [_] ++ qSuf) :: bSuf)
      (List.mem_append_right rPre List.mem_cons_self)).1
    simp at hreg
    omega
  | selfLoop rPre rSuf bPre bSuf _ _ pPre pSuf u _ _ hu _ _ _ _ _ =>
    have hr := (hp (bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf)
      (List.mem_append_right rPre List.mem_cons_self)).2
    have hv := (hr (pPre ++ [u] ++ pSuf)
      (List.mem_append_right bPre List.mem_cons_self)).2 u (by simp)
    rcases hu with rfl | rfl <;> simp at hv
  | sameSplit rPre rSuf bPre bSuf _ _ pPre pMid pSuf u v _ _ _ _ _ _ _ _ _ _ _ =>
    have hr := (hp (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf)
      (List.mem_append_right rPre List.mem_cons_self)).2
    have hlen := (hr (pPre ++ [u] ++ pMid ++ [v] ++ pSuf)
      (List.mem_append_right bPre List.mem_cons_self)).1
    simp at hlen
    omega

/-- With $0$ spots, there are no legal moves, so the first player loses in normal play. -/
@[category test, AMS 5 91]
theorem startPosition_zero_not_normalWin : ¬ NormalWin (startPosition 0) := by
  intro hwin
  cases hwin with
  | step hstep _ =>
    exact not_step_of_inert (by simp [startPosition]) _ hstep

/-- With $0$ spots, there are no legal moves, so the first player wins in misère play. -/
@[category test, AMS 5 91]
theorem startPosition_zero_misereWin : MisereWin (startPosition 0) :=
  MisereWin.terminal (not_step_of_inert (by simp [startPosition]))

/-- With $2$ spots, connecting the two isolated spots is a legal `merge` move yielding
`[[[1, 3, 1, 3]]]`. -/
@[category test, AMS 5 91]
theorem startPosition_two_merge_step : Step (startPosition 2) [[[1, 3, 1, 3]]] := by
  have hfresh : ∀ w ≥ 3, FreshIn w (startPosition 2) := by
    intro w hw
    refine ⟨hw, ?_⟩
    simp [startPosition, pairedVerts, regionPairedVerts, boundaryPairedVerts]
  simpa [startPosition, walkMerge, removeDead, removeDeadRegion, removeDeadBoundary] using
    Step.merge [] [] [] [] [] [] [] [] [] 0 0 3 4 5 (fun _ => ⟨rfl, rfl⟩)
      (fun _ => ⟨rfl, rfl⟩) (by decide) (hfresh 3 (by decide)) (hfresh 4 (by decide))
      (hfresh 5 (by decide)) (by decide) (by decide) (by decide)

/--
**Sprouts Conjecture (Normal Play).**
In normal-play planar Sprouts starting from $n \ge 1$ spots, the first player has a winning strategy
if and only if $n \equiv 3, 4, \text{ or } 5 \pmod 6$.
-/
@[category research open, AMS 5 91]
theorem normal_sprouts_conjecture (n : ℕ) (hn : 1 ≤ n) :
    NormalWin (startPosition n) ↔ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
  sorry

/--
**Misère Sprouts Conjecture.**
In misère-play planar Sprouts starting from $n \ge 1$ spots, the first player has a winning strategy
if and only if $n = 1$, or $n \neq 4$ and $n \equiv 0, 4, \text{ or } 5 \pmod 6$.
-/
@[category research open, AMS 5 91]
theorem misere_sprouts_conjecture (n : ℕ) (hn : 1 ≤ n) :
    MisereWin (startPosition n) ↔ n = 1 ∨ (n ≠ 4 ∧ (n % 6 = 0 ∨ n % 6 = 4 ∨ n % 6 = 5)) := by
  sorry

end Sprouts
