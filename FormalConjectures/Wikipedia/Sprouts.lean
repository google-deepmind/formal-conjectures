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
$n \equiv 0, 4, \text{ or } 5 \pmod 6$, except that $n = 1$ wins and $n = 4$ loses.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Sprouts_(game))
- D. Applegate, G. Jacobson, and D. Sleator, *Computer analysis of sprouts*,
  Technical Report CMU-CS-91-144, Carnegie Mellon University (1991).
- J. Lemoine and S. Viennot, *A further computer analysis of Sprouts*,
  arXiv:0706.0389 / *Computer analysis of Sprouts with nimbers*, arXiv:1008.2320 (2007–2015).
- J. Lemoine and S. Viennot, *Analysis of misère Sprouts game with reduced canonical trees*,
  arXiv:0908.4407 (2009).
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

/-- With $1$ spot, the first player loses in normal play. -/
@[category test, AMS 5 91]
theorem startPosition_one_not_normalWin : ¬ NormalWin (startPosition 1) := by
  intro hwin
  cases hwin with
  | @step _ q hstep hloss =>
    generalize hp : startPosition 1 = p at hstep
    cases hstep with
    | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v _ _ _ _ _ _ _ _ _ =>
      have hm : bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf ∈
          startPosition 1 := by simp [hp]
      simp only [startPosition, List.replicate_succ, List.replicate_zero, List.mem_singleton] at hm
      have hlen := congrArg List.length hm
      simp at hlen
      omega
    | sameSplit rPre rSuf bPre bSuf _ _ pPre pMid pSuf u v _ _ _ _ _ _ _ _ _ _ _ =>
      have hm : bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf ∈ startPosition 1 := by
        simp [hp]
      simp only [startPosition, List.replicate_succ, List.replicate_zero, List.mem_singleton] at hm
      have hpre : bPre = [] := by
        cases bPre with
        | nil => rfl
        | cons _ _ =>
          have hlen := congrArg List.length hm
          simp at hlen
      subst hpre
      simp only [List.nil_append, List.cons.injEq] at hm
      have hlen := congrArg List.length hm.1
      simp at hlen
      omega
    | selfLoop rPre rSuf bPre bSuf o1 o2 pPre pSuf u c uNew hu hu0 hbip hc huNew hcu =>
      have hm : bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf ∈ startPosition 1 := by simp [hp]
      simp only [startPosition, List.replicate_succ, List.replicate_zero, List.mem_singleton] at hm
      have hlen := congrArg List.length hm
      have hb0 : bPre = [] ∧ bSuf = [] := by
        cases bPre with
        | nil =>
          cases bSuf with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ => simp at hlen
        | cons _ _ => simp at hlen
      rcases hb0 with ⟨rfl, rfl⟩
      simp only [List.nil_append, List.cons.injEq, and_true] at hm
      have hu_eq : u = 0 := by
        have hum : u ∈ [0] := hm ▸ by simp
        simpa using hum
      subst hu_eq
      obtain ⟨rfl, rfl⟩ := hu0 rfl
      have hbip_nil : o1 = [] ∧ o2 = [] := by
        cases hbip
        exact ⟨rfl, rfl⟩
      rcases hbip_nil with ⟨rfl, rfl⟩
      have hr0 : rPre = [] ∧ rSuf = [] := by
        cases rPre with
        | nil =>
          cases rSuf with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ =>
            simp only [startPosition, List.replicate_succ, List.replicate_zero, List.nil_append,
              List.cons.injEq] at hp
            cases hp.2
        | cons _ _ =>
          simp only [startPosition, List.replicate_succ, List.replicate_zero, List.cons_append,
            List.cons.injEq] at hp
          have hlen' := congrArg List.length hp.2
          simp at hlen'
      rcases hr0 with ⟨rfl, rfl⟩
      simp only [List.nil_append, ↓reduceIte] at hloss
      obtain ⟨hq_win⟩ := hloss
      have hc3 : c ≥ 3 := hc.1
      have hu3 : uNew ≥ 3 := huNew.1
      let c' : ℕ := max c uNew + 1
      let u' : ℕ := c' + 1
      let v' : ℕ := c' + 2
      have hgt_c : c < c' := Nat.lt_succ_of_le (le_max_left c uNew)
      have hgt_u : uNew < c' := Nat.lt_succ_of_le (le_max_right c uNew)
      have hc'_ge : c' ≥ 3 := Nat.le_trans hc3 (Nat.le_of_lt hgt_c)
      have hu'_ge : u' ≥ 3 := Nat.le_trans hc'_ge (Nat.le_succ c')
      have hv'_ge : v' ≥ 3 := Nat.le_trans hu'_ge (Nat.le_succ u')
      have hnot : ∀ w : ℕ, w ≥ c' → w ∉ pairedVerts [[[uNew, c]], [[uNew, c]]] := by
        intro w hw hmem
        simp only [pairedVerts, regionPairedVerts, boundaryPairedVerts, List.mem_flatMap,
          List.mem_filter, decide_eq_true_eq] at hmem
        obtain ⟨r, hr, b, hb, hwb, _⟩ := hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          simp only [List.mem_singleton] at hb <;>
          subst hb <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hwb <;>
          rcases hwb with rfl | rfl
        · exact Nat.not_lt_of_ge hw hgt_u
        · exact Nat.not_lt_of_ge hw hgt_c
        · exact Nat.not_lt_of_ge hw hgt_u
        · exact Nat.not_lt_of_ge hw hgt_c
      have hstep2 : Step [[[uNew, c]], [[uNew, c]]]
          (let (uKeep, deadU) := splitKeep uNew u'
           let (vKeep, deadV) := splitKeep c v'
           let b1 := vKeep ++ [] ++ [] ++ uKeep ++ [c']
           let b2 := uKeep ++ [] ++ vKeep ++ [c']
           removeDead (deadU ++ deadV) ([] ++ (b1 :: []) :: (b2 :: []) :: [[[uNew, c]]])) := by
        refine Step.sameSplit [] [[[uNew, c]]] [] [] [] [] [] [] [] uNew c c' u' v'
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hu3))
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 3) hc3))
          (fun h => hcu h.2.symm) Bipartition.nil
          ⟨hc'_ge, hnot c' (le_refl c')⟩ ⟨hu'_ge, hnot u' (Nat.le_succ c')⟩
          ⟨hv'_ge, hnot v' (Nat.le_trans (Nat.le_succ c') (Nat.le_succ u'))⟩
          (Nat.ne_of_lt (Nat.lt_succ_self c'))
          (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self c') (Nat.lt_succ_self u')))
          (Nat.ne_of_lt (Nat.lt_succ_self u'))
      have hwin := hq_win _ hstep2
      have hspU : splitKeep uNew u' = ([], [uNew]) := by
        simp [splitKeep, Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hu3), hu3]
      have hspV : splitKeep c v' = ([], [c]) := by
        simp [splitKeep, Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hc3), hc3]
      have hc'_ne_u : c' ≠ uNew := Nat.ne_of_gt hgt_u
      have hc'_ne_c : c' ≠ c := Nat.ne_of_gt hgt_c
      have htarget :
          (let (uKeep, deadU) := splitKeep uNew u'
           let (vKeep, deadV) := splitKeep c v'
           let b1 := vKeep ++ [] ++ [] ++ uKeep ++ [c']
           let b2 := uKeep ++ [] ++ vKeep ++ [c']
           removeDead (deadU ++ deadV) ([] ++ (b1 :: []) :: (b2 :: []) :: [[[uNew, c]]])) =
            [[[c']], [[c']], [[]]] := by
        rw [hspU, hspV]
        simp [removeDead, removeDeadRegion, removeDeadBoundary, hc'_ne_u, hc'_ne_c]
      rw [htarget] at hwin
      cases hwin with
      | step hs _ =>
        exact not_step_of_inert (by simp [hc'_ge]) _ hs

/-- With $1$ spot, the first player wins in misère play. -/
@[category test, AMS 5 91]
theorem startPosition_one_misereWin : MisereWin (startPosition 1) := by
  have hc3 : FreshIn 3 (startPosition 1) := by
    refine ⟨by decide, ?_⟩
    simp [startPosition, pairedVerts, regionPairedVerts, boundaryPairedVerts]
  have hu4 : FreshIn 4 (startPosition 1) := by
    refine ⟨by decide, ?_⟩
    simp [startPosition, pairedVerts, regionPairedVerts, boundaryPairedVerts]
  have hstep1 : Step (startPosition 1) [[[4, 3]], [[4, 3]]] := by
    simpa [startPosition] using
      Step.selfLoop [] [] [] [] [] [] [] [] 0 3 4 (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩)
        Bipartition.nil hc3 hu4 (by decide)
  refine MisereWin.step hstep1 (MisereLoss.mk ?_ ?_)
  · have hc5 : FreshIn 5 [[[4, 3]], [[4, 3]]] := by
      refine ⟨by decide, ?_⟩
      simp [pairedVerts, regionPairedVerts, boundaryPairedVerts]
    have hu6 : FreshIn 6 [[[4, 3]], [[4, 3]]] := by
      refine ⟨by decide, ?_⟩
      simp [pairedVerts, regionPairedVerts, boundaryPairedVerts]
    have hv7 : FreshIn 7 [[[4, 3]], [[4, 3]]] := by
      refine ⟨by decide, ?_⟩
      simp [pairedVerts, regionPairedVerts, boundaryPairedVerts]
    refine ⟨_, Step.sameSplit [] [[[4, 3]]] [] [] [] [] [] [] [] 4 3 5 6 7
      (by decide) (by decide) (by decide) Bipartition.nil hc5 hu6 hv7
      (by decide) (by decide) (by decide)⟩
  · intro r hr
    refine MisereWin.terminal ?_
    generalize hq : ([[[4, 3]], [[4, 3]]] : Position) = p at hr
    cases hr with
    | merge rPre rSuf bPre bMid bSuf pPre pSuf qPre qSuf u v _ _ _ _ _ _ _ _ _ =>
      have hm : bPre ++ (pPre ++ [u] ++ pSuf) :: bMid ++ (qPre ++ [v] ++ qSuf) :: bSuf ∈
          [[[4, 3]], [[4, 3]]] := by simp [hq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm <;> have hlen := congrArg List.length hm <;> simp at hlen <;> omega
    | selfLoop rPre rSuf bPre bSuf _ _ pPre pSuf u _ _ hu _ _ _ _ _ =>
      have hm : bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf ∈ [[[4, 3]], [[4, 3]]] := by simp [hq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      have hm' : bPre ++ (pPre ++ [u] ++ pSuf) :: bSuf = [[4, 3]] := by
        rcases hm with h | h <;> exact h
      have hb : pPre ++ [u] ++ pSuf ∈ [[4, 3]] :=
        hm' ▸ List.mem_append_right bPre List.mem_cons_self
      simp only [List.mem_singleton] at hb
      have hu_mem : u ∈ [4, 3] := hb ▸ by simp
      rcases hu with rfl | rfl <;> simp at hu_mem
    | sameSplit rPre rSuf bPre bSuf o1 o2 pPre pMid pSuf u v c' uNew vNew hu0 hv0 hneq hbip hc' _ _ _ _ _ =>
      have hpos : rPre ++ (bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf) :: rSuf =
          [[[4, 3]], [[4, 3]]] := hq.symm
      have hreg_eq : bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf = [[4, 3]] := by
        have hmem : bPre ++ (pPre ++ [u] ++ pMid ++ [v] ++ pSuf) :: bSuf ∈ [[[4, 3]], [[4, 3]]] := by
          simp [← hpos]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h <;> exact h
      have hlen_reg := congrArg List.length hreg_eq
      have hb0 : bPre = [] ∧ bSuf = [] := by
        cases bPre with
        | nil =>
          cases bSuf with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ => simp at hlen_reg
        | cons _ _ => simp at hlen_reg
      rcases hb0 with ⟨rfl, rfl⟩
      have hb_eq : pPre ++ [u] ++ pMid ++ [v] ++ pSuf = [4, 3] := by simpa using hreg_eq
      have ho0 : o1 = [] ∧ o2 = [] := by cases hbip; exact ⟨rfl, rfl⟩
      rcases ho0 with ⟨rfl, rfl⟩
      have hp_len := congrArg List.length hb_eq
      simp only [List.length_append, List.length_cons, List.length_nil] at hp_len
      have hp1 : pPre = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hp2 : pMid = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hp3 : pSuf = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp1 hp2 hp3
      have huv_eq : u = 4 ∧ v = 3 := by simpa using hb_eq
      obtain ⟨rfl, rfl⟩ := huv_eq
      have hc'_ge : c' ≥ 3 := hc'.1
      have hc'_ne4 : c' ≠ 4 := fun h =>
        hc'.2 (by simp [h, pairedVerts, regionPairedVerts, boundaryPairedVerts])
      have hc'_ne3 : c' ≠ 3 := fun h =>
        hc'.2 (by simp [h, pairedVerts, regionPairedVerts, boundaryPairedVerts])
      have hlen_pos := congrArg List.length hpos
      have hr_cases : (rPre = [] ∧ rSuf = [[[4, 3]]]) ∨ (rPre = [[[4, 3]]] ∧ rSuf = []) := by
        cases rPre with
        | nil =>
          cases rSuf with
          | nil => simp at hlen_pos
          | cons a as =>
            cases as with
            | nil =>
              simp only [List.nil_append, List.cons.injEq, and_true] at hpos
              exact Or.inl ⟨rfl, congrArg (fun x => [x]) hpos.2⟩
            | cons _ _ => simp at hlen_pos
        | cons a as =>
          cases as with
          | nil =>
            cases rSuf with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hpos
              subst hpos
              exact Or.inr ⟨rfl, rfl⟩
            | cons _ _ => simp at hlen_pos
          | cons _ _ => simp at hlen_pos
      rcases hr_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hnorm :
            (let (uKeep, deadU) := splitKeep 4 uNew
             let (vKeep, deadV) := splitKeep 3 vNew
             let b1 := vKeep ++ [] ++ [] ++ uKeep ++ [c']
             let b2 := uKeep ++ [] ++ vKeep ++ [c']
             removeDead (deadU ++ deadV) ([] ++ (b1 :: []) :: (b2 :: []) :: [[[4, 3]]])) =
              [[[c']], [[c']], [[]]] := by
          simp [splitKeep, removeDead, removeDeadRegion, removeDeadBoundary, hc'_ne4, hc'_ne3]
        rw [hnorm]
        exact not_step_of_inert (by simp [hc'_ge])
      · have hnorm :
            (let (uKeep, deadU) := splitKeep 4 uNew
             let (vKeep, deadV) := splitKeep 3 vNew
             let b1 := vKeep ++ [] ++ [] ++ uKeep ++ [c']
             let b2 := uKeep ++ [] ++ vKeep ++ [c']
             removeDead (deadU ++ deadV) ([[[4, 3]]] ++ (b1 :: []) :: (b2 :: []) :: [])) =
              [[[]], [[c']], [[c']]] := by
          simp [splitKeep, removeDead, removeDeadRegion, removeDeadBoundary, hc'_ne4, hc'_ne3]
        rw [hnorm]
        exact not_step_of_inert (by simp [hc'_ge])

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
