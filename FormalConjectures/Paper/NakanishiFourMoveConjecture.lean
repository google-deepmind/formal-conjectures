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
# Nakanishi's 4-move conjecture

Nakanishi conjectured that every knot can be turned into the unknot by 4-moves and isotopy.
The conjecture holds for knots with at most 12 crossings, for closures of 3-braids, and for
closures of algebraic tangles. Askitas proved that every knot is 4-move equivalent to a knot
with trivial Alexander polynomial. Ali gave a diagrammatic reduction of the $(2,1)$-cable of
the figure-eight knot. The conjecture remains open for knots in general. It is false for links:
the Hopf link is not 4-move equivalent to the two-component unlink.

*References:*
* Y. Nakanishi, 1979.
* R. Kirby, *Problems in low-dimensional topology*, Problem 1.59(3).
* J. Przytycki, *3-coloring and other elementary invariants of knots*, 1994, Conjecture 2.2(a).
* N. Askitas, *The 4-move kills the Alexander polynomial*, arXiv:2606.24268, 2026.
* D. Ali, *Unknotting the $(2,1)$-cable of the figure-eight knot by 4-moves*,
  arXiv:2612.33831, 2026.
-/

@[expose] public section

open Relation

namespace NakanishiFourMoveConjecture

/-- A knot diagram recorded by a Gauss code. -/
structure Diagram where
  code : List ℤ

/-- The crossingless unknot diagram. -/
def unknotDiagram : Diagram := ⟨[]⟩

/-- Insert a local tangle into a diagram code. -/
def insertAt (code : List ℤ) (i : ℕ) (chunk : List ℤ) : List ℤ :=
  code.take i ++ chunk ++ code.drop i

/-- Reidemeister moves on Gauss codes. -/
inductive ReidemeisterMove : Diagram → Diagram → Prop
  | r1 {D E : Diagram} {a : ℤ} {i : ℕ} :
      a ≠ 0 → E.code = insertAt D.code i [a, -a] → ReidemeisterMove D E
  | r2 {D E : Diagram} {a b : ℤ} {i : ℕ} :
      a.natAbs ≠ b.natAbs → E.code = insertAt D.code i [a, b, -a, -b] → ReidemeisterMove D E
  | r3 {D E : Diagram} {a b c : ℤ} {i : ℕ} :
      (D.code.drop i).take 6 = [a, b, c, -a, -b, -c] →
        E.code = D.code.take i ++ [b, a, c, -b, -a, -c] ++ D.code.drop (i + 6) →
          ReidemeisterMove D E
  | symmMove {D E : Diagram} : ReidemeisterMove E D → ReidemeisterMove D E

/-- Reidemeister equivalence. -/
def ReidemeisterEq : Diagram → Diagram → Prop :=
  ReflTransGen ReidemeisterMove

/-- A 4-move inserts or deletes four half-twists on two parallel strands. -/
inductive FourMoveDiagram : Diagram → Diagram → Prop
  | insert {D E : Diagram} {a b c d : ℤ} {i : ℕ} :
      a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
        a.natAbs ≠ b.natAbs → a.natAbs ≠ c.natAbs → a.natAbs ≠ d.natAbs →
          b.natAbs ≠ c.natAbs → b.natAbs ≠ d.natAbs → c.natAbs ≠ d.natAbs →
            E.code = insertAt D.code i [a, b, c, d, -a, -b, -c, -d] →
              FourMoveDiagram D E
  | remove {D E : Diagram} : FourMoveDiagram E D → FourMoveDiagram D E

/-- Reidemeister equivalence of diagrams. -/
def diagramSetoid : Setoid Diagram where
  r := ReidemeisterEq
  iseqv := by
    refine ⟨fun D => ReflTransGen.refl, ?_, fun h₁ h₂ => ReflTransGen.trans h₁ h₂⟩
    intro D E h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hmove ih =>
      exact ReflTransGen.trans (ReflTransGen.single (ReidemeisterMove.symmMove hmove)) ih

/-- Isotopy classes of knots. -/
abbrev Knot := Quotient diagramSetoid

/-- The unknot. -/
def unknot : Knot := Quotient.mk diagramSetoid unknotDiagram

/-- A single 4-move on knot types: some diagrams of the two knots differ by a 4-move. -/
def SingleFourMove (K L : Knot) : Prop :=
  ∃ D E : Diagram,
    Quotient.mk diagramSetoid D = K ∧
      Quotient.mk diagramSetoid E = L ∧
        FourMoveDiagram D E

@[category test, AMS 57]
lemma singleFourMove_symm {K L : Knot} (h : SingleFourMove K L) : SingleFourMove L K := by
  obtain ⟨D, E, hD, hE, hmove⟩ := h
  exact ⟨E, D, hE, hD, FourMoveDiagram.remove hmove⟩

/-- 4-move equivalence of knots. -/
def FourMoveEquiv : Knot → Knot → Prop :=
  ReflTransGen SingleFourMove

/-- Reachability by at most `n` four-moves. -/
def FourMoveInSteps : ℕ → Knot → Knot → Prop
  | 0, K, L => K = L
  | n + 1, K, L =>
      FourMoveInSteps n K L ∨ ∃ M, FourMoveInSteps n K M ∧ SingleFourMove M L

/-- A knot system equipped with a symmetric 4-move relation. -/
structure FourMoveKnotSystem where
  Knot : Type
  unknot : Knot
  SingleFourMove : Knot → Knot → Prop
  singleFourMove_symm : ∀ {K L}, SingleFourMove K L → SingleFourMove L K

/-- 4-move equivalence in a knot system. -/
def FourMoveKnotSystem.FourMoveEquiv (S : FourMoveKnotSystem) : S.Knot → S.Knot → Prop :=
  ReflTransGen S.SingleFourMove

/-- The concrete 4-move system of classical knots. -/
def knotSystem : FourMoveKnotSystem where
  Knot := Knot
  unknot := unknot
  SingleFourMove := SingleFourMove
  singleFourMove_symm := singleFourMove_symm

/--
**Nakanishi's 4-move conjecture.**

Every knot is 4-move equivalent to the unknot.
-/
@[category research open, AMS 57]
theorem nakanishi_four_move_conjecture : ∀ K : Knot, FourMoveEquiv K unknot := by
  sorry

/--
**All knots are 4-move equivalent.**

This is equivalent to Nakanishi's conjecture.
-/
@[category research open, AMS 57]
theorem nakanishi_all_knots_four_move_equivalent : ∀ K L : Knot, FourMoveEquiv K L := by
  sorry

/-- 4-move equivalence is reflexive. -/
@[category test, AMS 57]
theorem fourMoveEquiv_refl (S : FourMoveKnotSystem) (K : S.Knot) : S.FourMoveEquiv K K :=
  ReflTransGen.refl

/-- 4-move equivalence is symmetric. -/
@[category test, AMS 57]
theorem fourMoveEquiv_symm (S : FourMoveKnotSystem) {K L : S.Knot}
    (h : S.FourMoveEquiv K L) : S.FourMoveEquiv L K := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hmove ih =>
    exact ReflTransGen.trans (ReflTransGen.single (S.singleFourMove_symm hmove)) ih

/-- 4-move equivalence is transitive. -/
@[category test, AMS 57]
theorem fourMoveEquiv_trans (S : FourMoveKnotSystem) {K L M : S.Knot}
    (hKL : S.FourMoveEquiv K L) (hLM : S.FourMoveEquiv L M) : S.FourMoveEquiv K M :=
  ReflTransGen.trans hKL hLM

/-- The unknot is 4-move equivalent to itself in zero moves. -/
@[category test, AMS 57]
theorem unknot_fourMoveEquiv_unknot : FourMoveEquiv unknot unknot :=
  ReflTransGen.refl

/-- Nakanishi's conjecture is equivalent to all knots being 4-move equivalent. -/
@[category test, AMS 57]
theorem nakanishi_iff_all_equivalent :
    (∀ K : Knot, FourMoveEquiv K unknot) ↔ ∀ K L : Knot, FourMoveEquiv K L := by
  constructor
  · intro h K L
    exact ReflTransGen.trans (h K) (fourMoveEquiv_symm knotSystem (h L))
  · intro h K
    exact h K unknot

/-- 4-move equivalence is equivalent to reachability in finitely many steps. -/
@[category test, AMS 57]
theorem fourMoveEquiv_iff_exists_steps (K L : Knot) :
    FourMoveEquiv K L ↔ ∃ n, FourMoveInSteps n K L := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hmove ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr ⟨_, hn, hmove⟩⟩
  · rintro ⟨n, hn⟩
    induction n generalizing L with
    | zero =>
      cases hn
      exact ReflTransGen.refl
    | succ n ih =>
      rcases hn with h | ⟨M, hsteps, hmove⟩
      · exact ih L h
      · exact ReflTransGen.tail (ih M hsteps) hmove

end NakanishiFourMoveConjecture
