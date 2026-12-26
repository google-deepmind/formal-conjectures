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

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Braid words, Markov equivalence, and the Jones polynomial

Defines signed braid words on $n$ strands, Markov equivalence for braid closures, the Kauffman
bracket state sum, writhe, and the normalized Jones polynomial.
-/

@[expose] public section

open Equiv Equiv.Perm Finset LaurentPolynomial Relation

namespace KnotTheory

/-- A signed Artin generator of the braid group on `n` strands. -/
inductive BraidGen (n : ℕ) where
  | pos : Fin (n - 1) → BraidGen n
  | neg : Fin (n - 1) → BraidGen n
  deriving DecidableEq, Repr

/-- A braid word on `n` strands. -/
abbrev BraidWord (n : ℕ) := List (BraidGen n)

/-- The inverse generator. -/
def BraidGen.inv {n : ℕ} : BraidGen n → BraidGen n
  | .pos i => .neg i
  | .neg i => .pos i

/-- The strand index of a generator. -/
def BraidGen.index {n : ℕ} : BraidGen n → ℕ
  | .pos i => i.1
  | .neg i => i.1

/-- Whether the generator is positive. -/
def BraidGen.isPos {n : ℕ} : BraidGen n → Bool
  | .pos _ => true
  | .neg _ => false

/-- The sign of a generator, `1` or `-1`. -/
def BraidGen.sign {n : ℕ} : BraidGen n → ℤ
  | .pos _ => 1
  | .neg _ => -1

/-- The transposition induced by a braid generator. -/
def genPerm {n : ℕ} (g : BraidGen n) : Perm (Fin n) :=
  if h : g.index + 1 < n then
    Equiv.swap ⟨g.index, Nat.lt_of_succ_lt h⟩ ⟨g.index + 1, h⟩
  else 1

/-- The permutation of the strands induced by a braid word. -/
def inducedPerm (n : ℕ) (w : BraidWord n) : Perm (Fin n) :=
  w.foldl (fun p g => genPerm g * p) 1

/-- The closure of `w` is a knot: there is at least one strand and the induced permutation is a
single cycle. -/
def IsKnotBraid (n : ℕ) (w : BraidWord n) : Prop :=
  1 ≤ n ∧ ∀ x y : Fin n, SameCycle (inducedPerm n w) x y

/-- Embed a generator on `n` strands into the braid group on `n+1` strands. -/
def embedGen {n : ℕ} (g : BraidGen n) : BraidGen (n + 1) :=
  match g with
  | .pos i => .pos ⟨i.1, by have := i.2; omega⟩
  | .neg i => .neg ⟨i.1, by have := i.2; omega⟩

/-- Embed a braid word on `n` strands into `n+1` strands. -/
def embedWord {n : ℕ} (w : BraidWord n) : BraidWord (n + 1) :=
  w.map embedGen

/-- The new positive generator used in Markov stabilization. -/
def stabPos {n : ℕ} (hn : 1 ≤ n) : BraidGen (n + 1) :=
  .pos ⟨n - 1, by omega⟩

/-- The new negative generator used in Markov stabilization. -/
def stabNeg {n : ℕ} (hn : 1 ≤ n) : BraidGen (n + 1) :=
  .neg ⟨n - 1, by omega⟩

/-- One Markov move, or one braid relation, on a braided word. -/
inductive MarkovStep : (Σ n, BraidWord n) → (Σ n, BraidWord n) → Prop where
  | cancel {n : ℕ} (g : BraidGen n) (rest : BraidWord n) :
      MarkovStep ⟨n, g :: g.inv :: rest⟩ ⟨n, rest⟩
  | cancelInv {n : ℕ} (g : BraidGen n) (rest : BraidWord n) :
      MarkovStep ⟨n, g.inv :: g :: rest⟩ ⟨n, rest⟩
  | farComm {n : ℕ} (g h : BraidGen n) (pre rest : BraidWord n)
      (hfar : g.index + 2 ≤ h.index ∨ h.index + 2 ≤ g.index) :
      MarkovStep ⟨n, pre ++ g :: h :: rest⟩ ⟨n, pre ++ h :: g :: rest⟩
  | braidRel {n : ℕ} (i : Fin (n - 1)) (j : Fin (n - 1)) (pre rest : BraidWord n)
      (hsucc : i.1 + 1 = j.1) :
      MarkovStep ⟨n, pre ++ .pos i :: .pos j :: .pos i :: rest⟩
        ⟨n, pre ++ .pos j :: .pos i :: .pos j :: rest⟩
  | cyclic {n : ℕ} (w₁ w₂ : BraidWord n) :
      MarkovStep ⟨n, w₁ ++ w₂⟩ ⟨n, w₂ ++ w₁⟩
  | stabilizePos {n : ℕ} (hn : 1 ≤ n) (w : BraidWord n) :
      MarkovStep ⟨n, w⟩ ⟨n + 1, embedWord w ++ [stabPos hn]⟩
  | stabilizeNeg {n : ℕ} (hn : 1 ≤ n) (w : BraidWord n) :
      MarkovStep ⟨n, w⟩ ⟨n + 1, embedWord w ++ [stabNeg hn]⟩

/-- Markov equivalence of braided words, including braids on different numbers of strands. -/
def MarkovEquiv (a b : Σ n, BraidWord n) : Prop :=
  EqvGen MarkovStep a b

/-- The closure of `w` is the unknot when `w` is Markov equivalent to the empty braid on one
strand. -/
def IsUnknotBraid (n : ℕ) (w : BraidWord n) : Prop :=
  MarkovEquiv ⟨n, w⟩ ⟨1, []⟩

/-- A port of a smoothed braid-closure diagram. -/
structure Port (n m : ℕ) where
  cross : Fin m
  pos : Fin n
  top : Bool
  deriving DecidableEq, Fintype, Repr

/-- The position paired with `p` by a generator acting on strands `i` and `i+1`. -/
def pairedPos (i p : ℕ) : ℕ :=
  if p = i then i + 1 else if p = i + 1 then i else p

lemma pairedPos_lt {n : ℕ} (g : BraidGen n) (p : Fin n) : pairedPos g.index p.1 < n := by
  have hi : g.index + 1 < n := by
    cases g with
    | pos j =>
      have := j.2
      simp [BraidGen.index]
      omega
    | neg j =>
      have := j.2
      simp [BraidGen.index]
      omega
  have hp := p.2
  simp [pairedPos]
  split_ifs <;> omega

/-- The smoothing partner of a port. An `A`-smoothing of a positive crossing is vertical. -/
def smoothPartner {n : ℕ} {w : BraidWord n} (s : Fin w.length → Bool) (p : Port n w.length) :
    Port n w.length :=
  let g := w.get p.cross
  let i := g.index
  let vertical := g.isPos == s p.cross
  if p.pos.1 = i ∨ p.pos.1 = i + 1 then
    if vertical then ⟨p.cross, p.pos, !p.top⟩
    else
      ⟨p.cross, ⟨pairedPos i p.pos.1, pairedPos_lt g p.pos⟩, p.top⟩
  else ⟨p.cross, p.pos, !p.top⟩

/-- The strand neighbour of a port, using the closure of the braid. -/
def strandPartner {n : ℕ} {w : BraidWord n} (p : Port n w.length) : Port n w.length :=
  if p.top then
    ⟨⟨(p.cross.1 + 1) % w.length, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      intro h
      exact Fin.elim0 (h ▸ p.cross)))⟩, p.pos, false⟩
  else
    ⟨⟨(p.cross.1 + w.length - 1) % w.length, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      intro h
      exact Fin.elim0 (h ▸ p.cross)))⟩, p.pos, true⟩

/-- The two neighbours of a port in the smoothed diagram. -/
def portNeighbors {n : ℕ} {w : BraidWord n} (s : Fin w.length → Bool) (p : Port n w.length) :
    Port n w.length × Port n w.length :=
  (smoothPartner s p, strandPartner p)

/-- Follow a component of the smoothed diagram. -/
def walkPorts {n : ℕ} {w : BraidWord n} (s : Fin w.length → Bool) :
    ℕ → Port n w.length → Port n w.length → List (Port n w.length)
  | 0, _, _ => []
  | fuel + 1, prev, cur =>
    let (a, b) := portNeighbors s cur
    let next := if a = prev then b else a
    cur :: walkPorts s fuel cur next

/-- The ports lying on the component of `p`. -/
def componentPorts {n : ℕ} {w : BraidWord n} (s : Fin w.length → Bool) (p : Port n w.length) :
    List (Port n w.length) :=
  let (a, _) := portNeighbors s p
  p :: walkPorts s (Fintype.card (Port n w.length)) p a

/-- Number of closed loops in a smoothed braid closure. The empty braid on `n` strands closes to
`n` circles. -/
def loopCount (n : ℕ) (w : BraidWord n) (s : Fin w.length → Bool) : ℕ :=
  if w.length = 0 then n
  else
    let ports :=
      (List.finRange w.length).flatMap fun k =>
        (List.finRange n).flatMap fun p => [⟨k, p, false⟩, ⟨k, p, true⟩]
    let rec count (remaining : List (Port n w.length)) (seen : List (Port n w.length)) : ℕ :=
      match remaining with
      | [] => 0
      | p :: ps =>
        if p ∈ seen then count ps seen
        else count ps (seen ++ componentPorts s p) + 1
    count ports []

/-- The Kauffman skein element `δ = -A^2 - A^{-2}`. -/
noncomputable def kauffmanDelta : LaurentPolynomial ℤ :=
  -T 2 - T (-2)

/-- The Kauffman bracket of a braid closure, as a state sum in the variable `A`. -/
noncomputable def kauffmanBracket (n : ℕ) (w : BraidWord n) : LaurentPolynomial ℤ :=
  ∑ s : Fin w.length → Bool,
    let a := (Finset.univ.filter fun k => s k).card
    let b := w.length - a
    T ((a : ℤ) - b) * kauffmanDelta ^ (loopCount n w s - 1)

/-- The writhe of a braid word, the sum of the signs of its generators. -/
def writhe (n : ℕ) (w : BraidWord n) : ℤ :=
  (w.map BraidGen.sign).sum

/-- The inverse of `-A^3`. -/
noncomputable def negA3Inv : LaurentPolynomial ℤ :=
  -T (-3)

/-- Integer powers of `-A^3`. -/
noncomputable def negA3zpow (k : ℤ) : LaurentPolynomial ℤ :=
  if 0 ≤ k then (-T 3) ^ k.toNat else negA3Inv ^ (-k).toNat

/-- The Jones polynomial of a braid closure, normalized so that the unknot has polynomial `1`.
Here the Jones variable is `t = A^{-4}`. -/
noncomputable def jonesPoly (n : ℕ) (w : BraidWord n) : LaurentPolynomial ℤ :=
  negA3zpow (-writhe n w) * kauffmanBracket n w

/-- The writhe is additive under concatenation of braid words. -/
theorem writhe_append {n : ℕ} (w₁ w₂ : BraidWord n) :
    writhe n (w₁ ++ w₂) = writhe n w₁ + writhe n w₂ := by
  simp [writhe, List.map_append, List.sum_append]

/-- The empty braid on one strand is the unknot, and its Jones polynomial is `1`. -/
theorem jonesPoly_unknot :
    jonesPoly 1 [] = 1 ∧ IsKnotBraid 1 [] ∧ IsUnknotBraid 1 [] := by
  refine ⟨?_, ⟨by omega, ?_⟩, EqvGen.refl _⟩
  · -- The empty diagram is a single circle, so the bracket and the Jones polynomial are `1`.
    simp [jonesPoly, writhe, negA3zpow, kauffmanBracket, loopCount, kauffmanDelta]
  · intro x y
    have : x = y := Subsingleton.elim _ _
    simpa [this] using SameCycle.refl (inducedPerm 1 []) y

/-- The positive one-crossing braid on two strands closes to the unknot. -/
theorem jonesPoly_stabilized_unknot :
    IsKnotBraid 2 [BraidGen.pos 0] ∧
      IsUnknotBraid 2 [BraidGen.pos 0] ∧
        jonesPoly 2 [BraidGen.pos 0] = 1 := by
  refine ⟨⟨by omega, ?_⟩, ?_, ?_⟩
  · decide
  · -- One Markov stabilization turns the empty one-strand braid into this word.
    have hstab : MarkovStep ⟨1, []⟩ ⟨2, [BraidGen.pos 0]⟩ := by
      simpa [embedWord, stabPos] using MarkovStep.stabilizePos (n := 1) (by omega) []
    exact EqvGen.symm _ _ (EqvGen.rel _ _ hstab)
  · -- Two smoothings: the `B`-smoothing has one loop and the `A`-smoothing has two.
    have hstates : (univ : Finset (Fin 1 → Bool)) =
        {fun _ => false, fun _ => true} := by decide
    have hfalse : loopCount 2 [BraidGen.pos 0] (fun _x => false) = 1 := by decide
    have htrue : loopCount 2 [BraidGen.pos 0] (fun _x => true) = 2 := by decide
    have hne : (fun _x : Fin 1 => false) ≠ fun _x => true := by decide
    have hw : writhe 2 [BraidGen.pos 0] = 1 := by decide
    have hbr : kauffmanBracket 2 [BraidGen.pos 0] = -T 3 := by
      unfold kauffmanBracket
      rw [hstates]
      dsimp
      rw [sum_pair hne]
      erw [hfalse, htrue]
      have hcardF : (univ.filter fun _x : Fin 1 => false).card = 0 := by decide
      have hcardT : (univ.filter fun _x : Fin 1 => true).card = 1 := by decide
      rw [hcardF, hcardT, pow_zero, mul_one, pow_one, kauffmanDelta]
      norm_num
      rw [sub_mul, neg_mul, ← T_add, ← T_add]
      ring
    unfold jonesPoly
    rw [hw]
    change negA3zpow (-1) * kauffmanBracket 2 [BraidGen.pos 0] = 1
    norm_num [negA3zpow, negA3Inv]
    rw [hbr, neg_mul, neg_neg, ← T_add]
    rfl

set_option maxHeartbeats 4000000 in
/-- The right-handed trefoil, the closure of `σ₀³`, has Jones polynomial
`-A^{-16} + A^{-12} + A^{-4}`. -/
theorem jonesPoly_trefoil_ne_one :
    IsKnotBraid 2 [BraidGen.pos 0, BraidGen.pos 0, BraidGen.pos 0] ∧
      jonesPoly 2 [BraidGen.pos 0, BraidGen.pos 0, BraidGen.pos 0] =
        -T (-16) + T (-12) + T (-4) ∧
        jonesPoly 2 [BraidGen.pos 0, BraidGen.pos 0, BraidGen.pos 0] ≠ 1 := by
  let w : BraidWord 2 := [BraidGen.pos 0, BraidGen.pos 0, BraidGen.pos 0]
  let st (a b c : Bool) : Fin 3 → Bool := fun k =>
    if k.1 = 0 then a else if k.1 = 1 then b else c
  have hstates : (univ : Finset (Fin 3 → Bool)) =
      {st false false false, st true false false, st false true false, st true true false,
        st false false true, st true false true, st false true true, st true true true} := by
    decide
  have hloops :
      loopCount 2 w (st false false false) = 3 ∧
        loopCount 2 w (st true false false) = 2 ∧
          loopCount 2 w (st false true false) = 2 ∧
            loopCount 2 w (st true true false) = 1 ∧
              loopCount 2 w (st false false true) = 2 ∧
                loopCount 2 w (st true false true) = 1 ∧
                  loopCount 2 w (st false true true) = 1 ∧
                    loopCount 2 w (st true true true) = 2 := by
    decide
  have hvalue : jonesPoly 2 w = -T (-16) + T (-12) + T (-4) := by
    rcases hloops with ⟨h000, h100, h010, h110, h001, h101, h011, h111⟩
    have hw : writhe 2 w = 3 := by decide
    have hbr : kauffmanBracket 2 w = T (-7) - T (-3) - T 5 := by
      unfold kauffmanBracket
      rw [hstates]
      dsimp
      repeat rw [sum_insert (by decide)]
      rw [sum_singleton]
      rw [h000, h100, h010, h110, h001, h101, h011, h111]
      have c000 : (univ.filter fun k => st false false false k).card = 0 := by decide
      have c100 : (univ.filter fun k => st true false false k).card = 1 := by decide
      have c010 : (univ.filter fun k => st false true false k).card = 1 := by decide
      have c110 : (univ.filter fun k => st true true false k).card = 2 := by decide
      have c001 : (univ.filter fun k => st false false true k).card = 1 := by decide
      have c101 : (univ.filter fun k => st true false true k).card = 2 := by decide
      have c011 : (univ.filter fun k => st false true true k).card = 2 := by decide
      have c111 : (univ.filter fun k => st true true true k).card = 3 := by decide
      erw [c000]
      erw [c100]
      erw [c110]
      erw [c111]
      norm_num
      simp only [kauffmanDelta]
      ring_nf
      rw [show w.length = 3 from rfl]
      simp only [← T_add, T_pow]
      norm_num
      ring
    unfold jonesPoly
    rw [hw]
    norm_num [negA3zpow, negA3Inv, hbr]
    have hpow : (-T (-3) : LaurentPolynomial ℤ) ^ 3 = -T (-9) := by
      ring_nf
      simp only [T_pow]
      ring
    rw [hpow, neg_mul, mul_sub, mul_sub, ← T_add, ← T_add, ← T_add]
    ring
  refine ⟨⟨by omega, ?_⟩, hvalue, ?_⟩
  · decide
  · intro h
    have hcoeff := congrArg (fun p : LaurentPolynomial ℤ => p.coeff (-16)) (hvalue.symm.trans h)
    have hleft : (-T (-16) + T (-12) + T (-4) : LaurentPolynomial ℤ).coeff (-16) = -1 := by
      change (AddMonoidAlgebra.coeff (-T (-16) + T (-12) + T (-4))) (-16) = -1
      simp only [T]
      norm_num
    have hright : (1 : LaurentPolynomial ℤ).coeff (-16) = 0 := by
      change (Finsupp.single (0 : ℤ) (1 : ℤ)) (-16) = 0
      simp
    rw [hright] at hcoeff
    norm_num at hcoeff

end KnotTheory
