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

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Saturation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# A 90-vertex connected 3-regular graph with $i(G) = 28 > 27 = \mu^*(G)$

This file constructs an explicit 90-vertex connected 3-regular simple graph `txg3Graph` whose
saturation number (minimum size of a maximal matching) is at most $27$ (in fact equal to $27$)
while its independent domination number is $28$, refuting TxGraffiti Conjecture 3.

## Construction

The graph is the incidence-plus-complement graph of a 27-variable, 36-clause unsatisfiable
$(3, B_2)$-SAT formula (every clause has 3 distinct literals and every literal appears exactly
twice):

- Vertices `0..35` correspond to the 36 clauses (four copies of a 9-clause gadget $H_9^*$).
- Vertices `36..89` correspond to the 54 literals (two opposite literals per variable, paired by
  27 matching edges).

The 27 variable-complement edges form a maximal matching of size $27$ because the 36 clause
vertices form an independent set.

To prove $i(G) \ge 28$, we partition the 90 vertices into the 6 external literal vertices
(3 external variables $x, y, z$) and four disjoint 21-vertex blocks (each consisting of 9 clauses
and 12 internal literal vertices of one copy of $H_9^*$). A pure-kernel bitmask check over the
$2^9 = 512$ clause-selection masks of $H_9^*$ establishes three local lower bounds per block:

1. Every block contributes at least $6$ vertices to any independent dominating set $D$.
2. If neither external literal $(a_k, b_k)$ of block $k$ lies in $D$, then block $k$ contributes
   at least $7$ vertices.
3. If $a_k \notin D$ and one of the two clauses of block $k$ containing $a_k$ lies in $D$, then
   block $k$ contributes at least $7$ vertices.

Combining the four blocks $(x, y)$, $(\neg x, y)$, $(z, \neg y)$, $(\neg z, \neg y)$ with the
3 external variable pairs immediately yields $|D| \ge 28$.
-/

@[expose] public section

namespace SimpleGraph.CubicIndepDomination

open Finset SimpleGraph

/-! ### Part 0: Balanced binary range checker and bit-packer -/

/-- Balanced binary-tree checker verifying `f x = true` for all `x ∈ [lo, lo + 2^d)`.
Recursion depth is `d` (logarithmic in range size). -/
def checkPow2 (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => f lo
  | d + 1 => checkPow2 f lo d && checkPow2 f (lo + 2 ^ d) d

private theorem checkPow2_spec {f : Nat → Bool} {lo d x : Nat}
    (h : checkPow2 f lo d = true) (hlo : lo ≤ x) (hhi : x < lo + 2 ^ d) :
    f x = true := by
  induction d generalizing lo with
  | zero =>
    have hx : x = lo := by simp at hhi; omega
    subst hx; exact h
  | succ d ih =>
    simp only [checkPow2, Bool.and_eq_true] at h
    by_cases hmid : x < lo + 2 ^ d
    · exact ih h.1 hlo hmid
    · apply ih h.2 (by omega)
      have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      omega

/-- Pack `n` booleans `f 0, ..., f (n - 1)` into the lowest `n` bits of a `Nat`. -/
def bitPack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bitPack f n ||| (if f n then 1 <<< n else 0)

private theorem bitPack_lt (f : Nat → Bool) (n : Nat) : bitPack f n < 2 ^ n := by
  induction n with
  | zero => simp [bitPack]
  | succ n ih =>
    unfold bitPack
    have hpow : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)
    have h1 : bitPack f n < 2 ^ (n + 1) := lt_trans ih hpow
    have h2 : (if f n then 1 <<< n else 0) < 2 ^ (n + 1) := by
      split_ifs
      · rw [Nat.shiftLeft_eq, one_mul]; exact hpow
      · exact Nat.two_pow_pos (n + 1)
    exact Nat.or_lt_two_pow h1 h2

private theorem testBit_bitPack (f : Nat → Bool) (n i : Nat) :
    (bitPack f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [bitPack]
  | succ n ih =>
    unfold bitPack
    rw [Nat.testBit_or, ih]
    by_cases hin : i = n
    · subst hin
      simp only [Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_or,
        Nat.lt_succ_self, decide_true, Bool.true_and]
      cases hfn : f i
      · simp
      · simp [Nat.testBit_shiftLeft]
    · have hbit : (if f n then 1 <<< n else 0).testBit i = false := by
        split_ifs
        · rw [Nat.testBit_shiftLeft]
          by_cases hge : n ≤ i
          · simp only [hge, decide_true, Bool.true_and]
            cases hd : i - n with
            | zero => omega
            | succ m => simp [Nat.testBit_succ]
          · simp [hge]
        · simp
      rw [hbit, Bool.or_false]
      have hiff : (i < n) ↔ (i < n + 1) := by omega
      simp [hiff]

/-! ### Part 1: The 9-clause gadget $H_9^*$ and pure-kernel bitmask verification -/

/-- The 9 clauses of the $(3, B_2)$-SAT gadget $H_9^*$.
Local variables `0` and `1` are the external literals $a$ (occurring twice positively) and $b$
(occurring once positively); local variables `2..7` are the 6 internal variables, each occurring
twice positively and twice negatively. -/
def h9Lit (i : Fin 9) (t : Fin 3) : Fin 8 × Bool :=
  match i.val, t.val with
  | 0, 0 => (0, false) | 0, 1 => (2, false) | 0, _ => (3, false)
  | 1, 0 => (0, false) | 1, 1 => (2, false) | 1, _ => (3, true)
  | 2, 0 => (1, false) | 2, 1 => (4, false) | 2, _ => (3, false)
  | 3, 0 => (5, true)  | 3, 1 => (7, true)  | 3, _ => (4, true)
  | 4, 0 => (7, false) | 4, 1 => (2, true)  | 4, _ => (5, true)
  | 5, 0 => (2, true)  | 5, 1 => (7, true)  | 5, _ => (6, false)
  | 6, 0 => (6, false) | 6, 1 => (7, false) | 6, _ => (5, false)
  | 7, 0 => (4, false) | 7, 1 => (3, true)  | 7, _ => (6, true)
  | _, 0 => (5, false) | _, 1 => (6, true)  | _, _ => (4, true)

/-- Does clause `i` contain the external literal $a$? -/
def h9HasA (i : Fin 9) : Bool := i.val == 0 || i.val == 1

/-- Does clause `i` contain the external literal $b$? -/
def h9HasB (i : Fin 9) : Bool := i.val == 2

/-- 6-bit mask of internal variables appearing positively in clause `i`. -/
def h9PosMask (i : Fin 9) : Nat :=
  match i.val with
  | 0 => 3 | 1 => 1 | 2 => 6 | 3 => 0 | 4 => 32 | 5 => 16 | 6 => 56 | 7 => 4 | _ => 8

/-- 6-bit mask of internal variables appearing negatively in clause `i`. -/
def h9NegMask (i : Fin 9) : Nat :=
  match i.val with
  | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 44 | 4 => 9 | 5 => 33 | 6 => 0 | 7 => 18 | _ => 20

/-- The two clauses in $H_9^*$ containing internal variable `j` positively. -/
def h9PosClauses (j : Fin 6) : Fin 9 × Fin 9 :=
  match j.val with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (2, 7) | 3 => (6, 8) | 4 => (5, 6) | _ => (4, 6)

/-- The two clauses in $H_9^*$ containing internal variable `j` negatively. -/
def h9NegClauses (j : Fin 6) : Fin 9 × Fin 9 :=
  match j.val with
  | 0 => (4, 5) | 1 => (1, 7) | 2 => (3, 8) | 3 => (3, 4) | 4 => (7, 8) | _ => (3, 5)

theorem h9HasA_iff (i : Fin 9) :
    h9HasA i = true ↔ ∃ t : Fin 3, h9Lit i t = (0, false) := by
  decide +revert

theorem h9HasB_iff (i : Fin 9) :
    h9HasB i = true ↔ ∃ t : Fin 3, h9Lit i t = (1, false) := by
  decide +revert

theorem h9PosMask_iff (i : Fin 9) (j : Fin 6) :
    Nat.testBit (h9PosMask i) j.val = true ↔
      ∃ t : Fin 3, h9Lit i t = (⟨j.val + 2, by omega⟩, false) := by
  decide +revert

theorem h9NegMask_iff (i : Fin 9) (j : Fin 6) :
    Nat.testBit (h9NegMask i) j.val = true ↔
      ∃ t : Fin 3, h9Lit i t = (⟨j.val + 2, by omega⟩, true) := by
  decide +revert

theorem h9PosMask_imp_clauses (i : Fin 9) (j : Fin 6) :
    Nat.testBit (h9PosMask i) j.val = true →
      i = (h9PosClauses j).1 ∨ i = (h9PosClauses j).2 := by
  decide +revert

theorem h9NegMask_imp_clauses (i : Fin 9) (j : Fin 6) :
    Nat.testBit (h9NegMask i) j.val = true →
      i = (h9NegClauses j).1 ∨ i = (h9NegClauses j).2 := by
  decide +revert

theorem h9Lit_ne_ext_neg (i : Fin 9) (t : Fin 3) :
    h9Lit i t ≠ (0, true) ∧ h9Lit i t ≠ (1, true) := by
  decide +revert

/-- Popcount of the lowest 6 bits of a natural number. -/
def pop6 (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0)

/-- Popcount of the lowest 9 bits of a natural number. -/
def pop9 (m : Nat) : Nat :=
  pop6 m + (if m.testBit 6 then 1 else 0) + (if m.testBit 7 then 1 else 0) +
  (if m.testBit 8 then 1 else 0)

/-- Union of `h9PosMask i` over clauses selected in the 9-bit mask `smask`. -/
def smaskPos (smask : Nat) : Nat :=
  (if smask.testBit 0 then h9PosMask 0 else 0) |||
  (if smask.testBit 1 then h9PosMask 1 else 0) |||
  (if smask.testBit 2 then h9PosMask 2 else 0) |||
  (if smask.testBit 3 then h9PosMask 3 else 0) |||
  (if smask.testBit 4 then h9PosMask 4 else 0) |||
  (if smask.testBit 5 then h9PosMask 5 else 0) |||
  (if smask.testBit 6 then h9PosMask 6 else 0) |||
  (if smask.testBit 7 then h9PosMask 7 else 0) |||
  (if smask.testBit 8 then h9PosMask 8 else 0)

/-- Union of `h9NegMask i` over clauses selected in the 9-bit mask `smask`. -/
def smaskNeg (smask : Nat) : Nat :=
  (if smask.testBit 0 then h9NegMask 0 else 0) |||
  (if smask.testBit 1 then h9NegMask 1 else 0) |||
  (if smask.testBit 2 then h9NegMask 2 else 0) |||
  (if smask.testBit 3 then h9NegMask 3 else 0) |||
  (if smask.testBit 4 then h9NegMask 4 else 0) |||
  (if smask.testBit 5 then h9NegMask 5 else 0) |||
  (if smask.testBit 6 then h9NegMask 6 else 0) |||
  (if smask.testBit 7 then h9NegMask 7 else 0) |||
  (if smask.testBit 8 then h9NegMask 8 else 0)

/-- 6-bit mask of positive internal literals placed in `D` given `smask` and free-choice `tval`. -/
def lposMask (smask tval : Nat) : Nat :=
  (63 ^^^ smaskPos smask) &&& (smaskNeg smask ||| tval)

/-- 6-bit mask of negative internal literals placed in `D` given `smask` and free-choice `tval`. -/
def lnegMask (smask tval : Nat) : Nat :=
  (63 ^^^ smaskNeg smask) &&& (smaskPos smask ||| (63 ^^^ tval))

/-- Check whether clause `i` is either selected in `smask` or satisfied by `(aT, bT, lpos, lneg)`. -/
def clauseDom (smask : Nat) (aT bT : Bool) (lpos lneg : Nat) (i : Fin 9) : Bool :=
  smask.testBit i.val ||
  (h9HasA i && aT) ||
  (h9HasB i && bT) ||
  ((h9PosMask i &&& lpos) != 0) ||
  ((h9NegMask i &&& lneg) != 0)

/-- Check whether all 9 clauses are dominated by `(smask, aT, bT, tval)`. -/
def allClausesDom (smask : Nat) (aT bT : Bool) (tval : Nat) : Bool :=
  let lpos := lposMask smask tval
  let lneg := lnegMask smask tval
  clauseDom smask aT bT lpos lneg 0 &&
  clauseDom smask aT bT lpos lneg 1 &&
  clauseDom smask aT bT lpos lneg 2 &&
  clauseDom smask aT bT lpos lneg 3 &&
  clauseDom smask aT bT lpos lneg 4 &&
  clauseDom smask aT bT lpos lneg 5 &&
  clauseDom smask aT bT lpos lneg 6 &&
  clauseDom smask aT bT lpos lneg 7 &&
  clauseDom smask aT bT lpos lneg 8

/-- Check that no `tval < 64` makes `allClausesDom smask aT bT tval = true`. -/
def noTvalSat64 (smask : Nat) (aT bT : Bool) : Bool :=
  checkPow2 (fun t => !(allClausesDom smask aT bT t)) 0 6

/-- Block weight lower bound induced by `smask`. -/
def smaskWeight (smask : Nat) : Nat :=
  pop9 smask + (6 - pop6 (smaskPos smask &&& smaskNeg smask))

/-- Verification predicate for a single clause mask `smask`. -/
def h9MaskOk (smask : Nat) : Bool :=
  let w := smaskWeight smask
  if w < 6 then
    noTvalSat64 smask true true
  else if w == 6 then
    let okFF := noTvalSat64 smask false false
    let hitA := smask.testBit 0 || smask.testBit 1
    let okFT := if hitA then noTvalSat64 smask false true else true
    okFF && okFT
  else
    true

theorem h9AllMasksOk_512 : checkPow2 h9MaskOk 0 9 = true := by
  rfl

private theorem allClausesDom_false_of_noTvalSat64 {smask tval : Nat} {aT bT : Bool}
    (h : noTvalSat64 smask aT bT = true) (hlt : tval < 64) :
    allClausesDom smask aT bT tval = false := by
  have h1 := checkPow2_spec h (Nat.zero_le tval) (by simpa using hlt)
  simpa using h1

private theorem clauseDom_mono {smask lpos lneg : Nat} {a1 a2 b1 b2 : Bool} {i : Fin 9}
    (ha : a1 = true → a2 = true) (hb : b1 = true → b2 = true)
    (h : clauseDom smask a1 b1 lpos lneg i = true) :
    clauseDom smask a2 b2 lpos lneg i = true := by
  unfold clauseDom at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with (((h1 | ⟨h2a, h2b⟩) | ⟨h3a, h3b⟩) | h4) | h5
  · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h2a, ha h2b⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨h3a, hb h3b⟩))
  · exact Or.inl (Or.inr h4)
  · exact Or.inr h5

private theorem allClausesDom_mono {smask tval : Nat} {a1 a2 b1 b2 : Bool}
    (ha : a1 = true → a2 = true) (hb : b1 = true → b2 = true)
    (h : allClausesDom smask a1 b1 tval = true) :
    allClausesDom smask a2 b2 tval = true := by
  unfold allClausesDom at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨clauseDom_mono ha hb h0, clauseDom_mono ha hb h1⟩,
    clauseDom_mono ha hb h2⟩, clauseDom_mono ha hb h3⟩,
    clauseDom_mono ha hb h4⟩, clauseDom_mono ha hb h5⟩,
    clauseDom_mono ha hb h6⟩, clauseDom_mono ha hb h7⟩, clauseDom_mono ha hb h8⟩

/-- Summary of the pure-kernel bitmask check: any valid `(smask, aT, bT, tval)` satisfies the
three local weight bounds. -/
theorem h9_weight_bounds {smask tval : Nat} {aT bT : Bool}
    (hsm : smask < 512) (htv : tval < 64)
    (hsat : allClausesDom smask aT bT tval = true) :
    6 ≤ smaskWeight smask ∧
    (aT = false → bT = false → 7 ≤ smaskWeight smask) ∧
    (aT = false → (smask.testBit 0 || smask.testBit 1) = true → 7 ≤ smaskWeight smask) := by
  have hok := checkPow2_spec h9AllMasksOk_512 (Nat.zero_le smask) (by simpa using hsm)
  unfold h9MaskOk at hok
  have hge6 : 6 ≤ smaskWeight smask := by
    by_contra hlt
    have hlt' : smaskWeight smask < 6 := by omega
    simp only [hlt', ↓reduceIte] at hok
    have hsatTT := allClausesDom_mono (a2 := true) (b2 := true) (fun _ => rfl) (fun _ => rfl) hsat
    have hfalse := allClausesDom_false_of_noTvalSat64 hok htv
    rw [hsatTT] at hfalse
    exact Bool.noConfusion hfalse
  refine ⟨hge6, ?_, ?_⟩
  · intro ha hb
    by_contra hlt
    have heq : smaskWeight smask = 6 := by omega
    rw [heq] at hok
    have hok' : noTvalSat64 smask false false = true := by
      simp only [show ¬ (6 < 6) by omega, ↓reduceIte, beq_self_eq_true, Bool.and_eq_true] at hok
      exact hok.1
    subst ha; subst hb
    have hfalse := allClausesDom_false_of_noTvalSat64 hok' htv
    rw [hsat] at hfalse
    exact Bool.noConfusion hfalse
  · intro ha hhit
    by_contra hlt
    have heq : smaskWeight smask = 6 := by omega
    rw [heq] at hok
    have hok' : noTvalSat64 smask false true = true := by
      simp only [show ¬ (6 < 6) by omega, ↓reduceIte, beq_self_eq_true, hhit,
        Bool.and_eq_true] at hok
      exact hok.2
    subst ha
    have hsatFT := allClausesDom_mono (a2 := false) (b2 := true) (fun h => h) (fun _ => rfl) hsat
    have hfalse := allClausesDom_false_of_noTvalSat64 hok' htv
    rw [hsatFT] at hfalse
    exact Bool.noConfusion hfalse

/-! ### Part 2: The 90-vertex connected 3-regular graph `txg3Graph` -/

/-- Clause vertex `9 * k + i` for copy `k : Fin 4` and template index `i : Fin 9`. -/
def clauseVert (k : Fin 4) (i : Fin 9) : Fin 90 :=
  ⟨9 * k.val + i.val, by omega⟩

/-- Literal vertex `36 + 2 * v + neg.toNat` for variable `v : Fin 27` and sign `neg : Bool`. -/
def litVert (v : Fin 27) (neg : Bool) : Fin 90 :=
  ⟨36 + 2 * v.val + neg.toNat, by cases neg <;> simp <;> omega⟩

/-- Positive external literal $a_k$ of copy `k : Fin 4`. -/
def extA (k : Fin 4) : Fin 90 :=
  match k.val with
  | 0 => litVert 0 false
  | 1 => litVert 0 true
  | 2 => litVert 2 false
  | _ => litVert 2 true

/-- Positive external literal $b_k$ of copy `k : Fin 4`. -/
def extB (k : Fin 4) : Fin 90 :=
  match k.val with
  | 0 => litVert 1 false
  | 1 => litVert 1 false
  | 2 => litVert 1 true
  | _ => litVert 1 true

/-- Internal variable `3 + 6 * k + j` of copy `k : Fin 4`, index `j : Fin 6`. -/
def intVar (k : Fin 4) (j : Fin 6) : Fin 27 :=
  ⟨3 + 6 * k.val + j.val, by omega⟩

/-- Literal vertex corresponding to template literal `(lv, neg)` inside copy `k : Fin 4`. -/
def copyLitVert (k : Fin 4) (lv : Fin 8) (neg : Bool) : Fin 90 :=
  match lv.val with
  | 0 =>
    match k.val with
    | 0 => litVert 0 neg
    | 1 => litVert 0 (!neg)
    | 2 => litVert 2 neg
    | _ => litVert 2 (!neg)
  | 1 =>
    match k.val with
    | 0 => litVert 1 neg
    | 1 => litVert 1 neg
    | 2 => litVert 1 (!neg)
    | _ => litVert 1 (!neg)
  | n + 2 =>
    if h : n < 6 then litVert (intVar k ⟨n, h⟩) neg else ⟨0, by omega⟩

/-- The `t`-th literal vertex appearing in clause `c` (`c < 36`). -/
def clauseNbr (c : Fin 36) (t : Fin 3) : Fin 90 :=
  let k : Fin 4 := ⟨c.val / 9, by omega⟩
  let i : Fin 9 := ⟨c.val % 9, by omega⟩
  let p := h9Lit i t
  copyLitVert k p.1 p.2

/-- Does clause `c` (`c < 36`) contain vertex `v`? -/
def clauseHasVert (c : Fin 36) (v : Fin 90) : Bool :=
  (clauseNbr c 0 == v) || (clauseNbr c 1 == v) || (clauseNbr c 2 == v)

/-- Boolean adjacency predicate of the 90-vertex 3-regular graph `txg3Graph`. -/
def txg3AdjBool (u v : Fin 90) : Bool :=
  if hu : u.val < 36 then
    if v.val < 36 then false
    else clauseHasVert ⟨u.val, hu⟩ v
  else
    if hv : v.val < 36 then clauseHasVert ⟨v.val, hv⟩ u
    else decide ((u.val - 36) / 2 = (v.val - 36) / 2 ∧ u.val ≠ v.val)

theorem txg3AdjBool_symm (u v : Fin 90) : txg3AdjBool u v = txg3AdjBool v u := by
  unfold txg3AdjBool
  split_ifs with hu hv
  · rfl
  · rfl
  · rfl
  · simp [eq_comm]

theorem txg3AdjBool_irrefl (u : Fin 90) : txg3AdjBool u u = false := by
  unfold txg3AdjBool
  split_ifs with hu
  · rfl
  · simp

/-- The 90-vertex connected 3-regular counterexample to TxGraffiti Conjecture 3. -/
def txg3Graph : SimpleGraph (Fin 90) where
  Adj u v := txg3AdjBool u v = true
  symm := ⟨fun u v h => by rwa [txg3AdjBool_symm]⟩
  loopless := ⟨fun u h => by rw [txg3AdjBool_irrefl] at h; exact Bool.noConfusion h⟩

instance : DecidableRel txg3Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (txg3AdjBool u v = true))

/-! ### Part 3: Connectivity and maximal matching of size 27 -/

private def bfsParentArr : Array Nat :=
  #[0, 36, 44, 49, 43, 43, 52, 45, 47, 37, 37, 38, 59, 55, 55, 64, 57, 63, 68, 69,
    39, 71, 67, 67, 74, 70, 71, 80, 81, 39, 83, 79, 79, 86, 82, 83, 0, 36, 2, 38,
    18, 27, 0, 42, 0, 44, 2, 46, 49, 4, 5, 7, 4, 5, 9, 54, 9, 10, 11, 58,
    61, 13, 14, 16, 13, 14, 18, 66, 20, 68, 20, 70, 26, 21, 75, 25, 77, 21, 27, 78,
    29, 80, 29, 82, 35, 30, 87, 34, 89, 30]

private def bfsDepthArr : Array Nat :=
  #[0, 2, 2, 5, 3, 3, 5, 3, 5, 3, 3, 4, 7, 6, 6, 8, 5, 7, 7, 8,
    5, 8, 10, 10, 10, 7, 8, 7, 8, 5, 8, 10, 10, 10, 7, 8, 1, 2, 3, 4,
    8, 8, 1, 2, 1, 2, 3, 4, 5, 4, 4, 4, 4, 4, 4, 5, 4, 4, 5, 6,
    8, 7, 7, 6, 7, 7, 8, 9, 6, 7, 6, 7, 9, 9, 9, 8, 10, 9, 8, 9,
    6, 7, 6, 7, 9, 9, 9, 8, 10, 9]

private def bfsParent (v : Fin 90) : Fin 90 :=
  let p := bfsParentArr.getD v.val 0
  if h : p < 90 then ⟨p, h⟩ else 0

private def bfsDepth (v : Fin 90) : Nat :=
  bfsDepthArr.getD v.val 0

private def bfsStepOk (n : Nat) : Bool :=
  if h : n < 90 then
    if n == 0 then true
    else
      let v : Fin 90 := ⟨n, h⟩
      let p := bfsParent v
      txg3AdjBool v p && decide (bfsDepth p < bfsDepth v)
  else true

private theorem bfsStepOk_all : checkPow2 bfsStepOk 0 7 = true := by
  rfl

private theorem reachable_zero_aux : ∀ d : Nat, ∀ v : Fin 90, bfsDepth v ≤ d →
    txg3Graph.Reachable v 0
  | 0, v, hd => by
    by_cases hv : v.val = 0
    · have : v = 0 := Fin.ext hv; subst this; exact SimpleGraph.Reachable.rfl
    · have hok := checkPow2_spec bfsStepOk_all (Nat.zero_le v.val) (by omega)
      unfold bfsStepOk at hok
      simp only [v.isLt, ↓reduceDIte, Fin.eta, beq_iff_eq, hv, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hok
      omega
  | d + 1, v, hd => by
    by_cases hv : v.val = 0
    · have : v = 0 := Fin.ext hv; subst this; exact SimpleGraph.Reachable.rfl
    · have hok := checkPow2_spec bfsStepOk_all (Nat.zero_le v.val) (by omega)
      unfold bfsStepOk at hok
      simp only [v.isLt, ↓reduceDIte, Fin.eta, beq_iff_eq, hv, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hok
      have hadj : txg3Graph.Adj v (bfsParent v) := hok.1
      have hlt : bfsDepth (bfsParent v) ≤ d := by omega
      exact hadj.reachable.trans (reachable_zero_aux d (bfsParent v) hlt)

/-- `txg3Graph` is connected. -/
theorem txg3Graph_connected : txg3Graph.Connected := by
  refine SimpleGraph.Connected.mk (fun u v => ?_)
  exact (reachable_zero_aux (bfsDepth u) u le_rfl).trans
    (reachable_zero_aux (bfsDepth v) v le_rfl).symm

/-- Matching edge `s(litVert v false, litVert v true)` for variable `v : Fin 27`. -/
def matchEdge (v : Fin 27) : Sym2 (Fin 90) :=
  s(litVert v false, litVert v true)

/-- The 27 variable-complement edges of `txg3Graph`. -/
def txg3Matching : Finset (Sym2 (Fin 90)) :=
  Finset.univ.image matchEdge

theorem litVert_adj_neg (v : Fin 27) : txg3Graph.Adj (litVert v false) (litVert v true) := by
  change txg3AdjBool (litVert v false) (litVert v true) = true
  unfold txg3AdjBool litVert
  simp only [Bool.toNat_false, Bool.toNat_true,
    show ¬ (36 + 2 * v.val + 0 < 36) by omega,
    show ¬ (36 + 2 * v.val + 1 < 36) by omega, ↓reduceDIte, decide_eq_true_eq]
  omega

theorem txg3Matching_card : txg3Matching.card = 27 := by
  unfold txg3Matching
  rw [Finset.card_image_of_injective]
  · simp
  · intro v1 v2 h
    unfold matchEdge at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrArg Fin.val h1; unfold litVert at this; simp at this; ext; omega
    · have := congrArg Fin.val h1; unfold litVert at this; simp at this; ext; omega

theorem txg3Matching_subset_edgeSet : (txg3Matching : Set (Sym2 (Fin 90))) ⊆ txg3Graph.edgeSet := by
  intro e he
  simp only [Finset.mem_coe, txg3Matching, Finset.mem_image, Finset.mem_univ, true_and] at he
  rcases he with ⟨v, rfl⟩
  exact litVert_adj_neg v

theorem txg3Matching_pairwise_disjoint :
    ∀ e1 ∈ txg3Matching, ∀ e2 ∈ txg3Matching, e1 ≠ e2 → ∀ x : Fin 90, ¬ (x ∈ e1 ∧ x ∈ e2) := by
  intro e1 he1 e2 he2 hne x ⟨hx1, hx2⟩
  simp only [txg3Matching, Finset.mem_image, Finset.mem_univ, true_and] at he1 he2
  rcases he1 with ⟨v1, rfl⟩
  rcases he2 with ⟨v2, rfl⟩
  unfold matchEdge at hx1 hx2
  rw [Sym2.mem_iff] at hx1 hx2
  have hv : v1 = v2 := by
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
      (have := congrArg Fin.val h; unfold litVert at this; simp at this; ext; omega)
  exact hne (hv ▸ rfl)

theorem txg3Matching_maximal :
    ∀ e ∈ txg3Graph.edgeSet, ∃ e' ∈ txg3Matching, ∃ x : Fin 90, x ∈ e ∧ x ∈ e' := by
  intro e he
  induction e using Sym2.ind with
  | _ u w =>
    have hadj : txg3AdjBool u w = true := he
    have hge : 36 ≤ u.val ∨ 36 ≤ w.val := by
      by_contra hlt
      push Not at hlt
      unfold txg3AdjBool at hadj
      simp only [hlt.1, hlt.2, ↓reduceDIte, ↓reduceIte] at hadj
      exact Bool.noConfusion hadj
    rcases hge with hu | hw
    · let v : Fin 27 := ⟨(u.val - 36) / 2, by omega⟩
      refine ⟨matchEdge v, Finset.mem_image_of_mem _ (Finset.mem_univ v), u,
        Sym2.mem_mk_left u w, ?_⟩
      unfold matchEdge
      rw [Sym2.mem_iff]
      by_cases hp : (u.val - 36) % 2 = 0
      · left; ext; unfold litVert; simp [v]; omega
      · right; ext; unfold litVert; simp [v]; omega
    · let v : Fin 27 := ⟨(w.val - 36) / 2, by omega⟩
      refine ⟨matchEdge v, Finset.mem_image_of_mem _ (Finset.mem_univ v), w,
        Sym2.mem_mk_right u w, ?_⟩
      unfold matchEdge
      rw [Sym2.mem_iff]
      by_cases hp : (w.val - 36) % 2 = 0
      · left; ext; unfold litVert; simp [v]; omega
      · right; ext; unfold litVert; simp [v]; omega

/-- The 27-edge maximal matching as a `SimpleGraph.Subgraph`. -/
def txg3MatchingSubgraph : txg3Graph.Subgraph where
  verts := {v : Fin 90 | 36 ≤ v.val}
  Adj u v := 36 ≤ u.val ∧ 36 ≤ v.val ∧ (u.val - 36) / 2 = (v.val - 36) / 2 ∧ u.val ≠ v.val
  adj_sub := fun {u v} h => by
    change txg3AdjBool u v = true
    unfold txg3AdjBool
    simp only [show ¬ u.val < 36 by omega, show ¬ v.val < 36 by omega, ↓reduceDIte,
      decide_eq_true_eq]
    exact ⟨h.2.2.1, h.2.2.2⟩
  edge_vert := fun {u _} h => h.1
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩

theorem txg3MatchingSubgraph_isMatching : txg3MatchingSubgraph.IsMatching := by
  intro u hu
  have hu36 : 36 ≤ u.val := hu
  let v : Fin 27 := ⟨(u.val - 36) / 2, by omega⟩
  let mate : Fin 90 := if (u.val - 36) % 2 = 0 then litVert v true else litVert v false
  refine ⟨mate, ?_, ?_⟩
  · refine ⟨hu36, ?_, ?_, ?_⟩
    · dsimp [mate]; split_ifs <;> (unfold litVert; simp; try omega)
    · dsimp [mate]; split_ifs <;> (unfold litVert; simp [v]; try omega)
    · dsimp [mate]; split_ifs <;> (unfold litVert; simp [v]; try omega)
  · intro w hw
    rcases hw with ⟨_, hw36, hdiv, hne⟩
    ext
    dsimp [mate]
    split_ifs with hp <;> (unfold litVert; simp [v]; try omega)

theorem txg3MatchingSubgraph_edgeSet_eq :
    txg3MatchingSubgraph.edgeSet = (txg3Matching : Set (Sym2 (Fin 90))) := by
  ext e
  induction e using Sym2.ind with
  | _ u w =>
    simp only [Subgraph.mem_edgeSet, Finset.mem_coe, txg3Matching, Finset.mem_image,
      Finset.mem_univ, true_and, matchEdge, Sym2.eq_iff]
    constructor
    · rintro ⟨hu36, hw36, hdiv, hne⟩
      refine ⟨⟨(u.val - 36) / 2, by omega⟩, ?_⟩
      by_cases hp : (u.val - 36) % 2 = 0
      · left; constructor <;> (ext; unfold litVert; simp; try omega)
      · right; constructor <;> (ext; unfold litVert; simp; try omega)
    · rintro ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        refine ⟨by unfold litVert; simp; try omega, by unfold litVert; simp; try omega,
          by unfold litVert; simp; try omega, by unfold litVert; simp; try omega⟩

theorem txg3MatchingSubgraph_maximal (u w : Fin 90) (hadj : txg3Graph.Adj u w) :
    u ∈ txg3MatchingSubgraph.verts ∨ w ∈ txg3MatchingSubgraph.verts := by
  by_contra h
  push Not at h
  change txg3AdjBool u w = true at hadj
  unfold txg3AdjBool at hadj
  have hu : u.val < 36 := by
    have : ¬ (36 ≤ u.val) := h.1; omega
  have hw : w.val < 36 := by
    have : ¬ (36 ≤ w.val) := h.2; omega
  simp only [hu, hw, ↓reduceDIte, ↓reduceIte] at hadj
  exact Bool.noConfusion hadj

/-! ### Part 4: Neighborhood classification and 3-regularity -/

private theorem copyLitVert_ge_36 (k : Fin 4) (lv : Fin 8) (neg : Bool) :
    36 ≤ (copyLitVert k lv neg).val := by
  unfold copyLitVert
  match hlv : lv.val with
  | 0 =>
    fin_cases k <;> (unfold litVert; cases neg <;> simp)
  | 1 =>
    fin_cases k <;> (unfold litVert; cases neg <;> simp)
  | n + 2 =>
    have hn : n < 6 := by omega
    simp only [hn, ↓reduceDIte]
    unfold litVert; dsimp; omega

/-- Helper: clause-literal adjacency inside copy `k`. -/
private theorem clauseVert_adj_copyLitVert (k : Fin 4) (i : Fin 9) (t : Fin 3) :
    txg3Graph.Adj (clauseVert k i) (copyLitVert k (h9Lit i t).1 (h9Lit i t).2) := by
  change txg3AdjBool (clauseVert k i) (copyLitVert k (h9Lit i t).1 (h9Lit i t).2) = true
  unfold txg3AdjBool
  have hc : (clauseVert k i).val < 36 := by unfold clauseVert; dsimp; omega
  have hl : ¬ (copyLitVert k (h9Lit i t).1 (h9Lit i t).2).val < 36 := by
    have := copyLitVert_ge_36 k (h9Lit i t).1 (h9Lit i t).2; omega
  simp only [hc, hl, ↓reduceDIte, ↓reduceIte]
  unfold clauseHasVert clauseNbr
  have hdiv : (clauseVert k i).val / 9 = k.val := by unfold clauseVert; dsimp; omega
  have hmod : (clauseVert k i).val % 9 = i.val := by unfold clauseVert; dsimp; omega
  have hk : (⟨(clauseVert k i).val / 9, by omega⟩ : Fin 4) = k := Fin.ext hdiv
  have hi : (⟨(clauseVert k i).val % 9, by omega⟩ : Fin 9) = i := Fin.ext hmod
  simp only [hk, hi, Bool.or_eq_true, beq_iff_eq]
  fin_cases t
  · left; left; rfl
  · left; right; rfl
  · right; rfl

/-- Every neighbor of `clauseVert k i` is one of its 3 literal vertices in copy `k`. -/
private theorem adj_clauseVert_imp (k : Fin 4) (i : Fin 9) (w : Fin 90)
    (h : txg3Graph.Adj (clauseVert k i) w) :
    ∃ t : Fin 3, w = copyLitVert k (h9Lit i t).1 (h9Lit i t).2 := by
  change txg3AdjBool (clauseVert k i) w = true at h
  unfold txg3AdjBool at h
  have hc : (clauseVert k i).val < 36 := by unfold clauseVert; dsimp; omega
  simp only [hc, ↓reduceDIte] at h
  by_cases hw : w.val < 36
  · simp only [hw, ↓reduceIte] at h; exact Bool.noConfusion h
  · simp only [hw, ↓reduceIte] at h
    unfold clauseHasVert clauseNbr at h
    have hdiv : (clauseVert k i).val / 9 = k.val := by unfold clauseVert; dsimp; omega
    have hmod : (clauseVert k i).val % 9 = i.val := by unfold clauseVert; dsimp; omega
    have hk : (⟨(clauseVert k i).val / 9, by omega⟩ : Fin 4) = k := Fin.ext hdiv
    have hi : (⟨(clauseVert k i).val % 9, by omega⟩ : Fin 9) = i := Fin.ext hmod
    simp only [hk, hi, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h0 | h1) | h2
    · exact ⟨0, h0.symm⟩
    · exact ⟨1, h1.symm⟩
    · exact ⟨2, h2.symm⟩

/-- Every clause neighbor of an internal literal vertex `litVert (intVar k j) neg` belongs to copy
`k` and contains that template literal. -/
private theorem adj_intLit_imp (k : Fin 4) (j : Fin 6) (neg : Bool) (w : Fin 90)
    (h : txg3Graph.Adj (litVert (intVar k j) neg) w) :
    w = litVert (intVar k j) (!neg) ∨
    ∃ i : Fin 9, w = clauseVert k i ∧
      (if neg then Nat.testBit (h9NegMask i) j.val else Nat.testBit (h9PosMask i) j.val) = true := by
  change txg3AdjBool (litVert (intVar k j) neg) w = true at h
  unfold txg3AdjBool at h
  have hu : ¬ (litVert (intVar k j) neg).val < 36 := by
    unfold litVert; dsimp; omega
  simp only [hu, ↓reduceDIte] at h
  by_cases hw : w.val < 36
  · simp only [hw, ↓reduceDIte] at h
    right
    obtain ⟨k', hk'⟩ : ∃ k' : Fin 4, k' = ⟨w.val / 9, by omega⟩ := ⟨_, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin 9, i = ⟨w.val % 9, by omega⟩ := ⟨_, rfl⟩
    have hw_eq : w = clauseVert k' i := by
      ext; unfold clauseVert
      have hk'v : k'.val = w.val / 9 := congrArg Fin.val hk'
      have hiv : i.val = w.val % 9 := congrArg Fin.val hi
      dsimp; omega
    unfold clauseHasVert clauseNbr at h
    simp only [← hk', ← hi, Bool.or_eq_true, beq_iff_eq] at h
    have hex : ∃ t : Fin 3, copyLitVert k' (h9Lit i t).1 (h9Lit i t).2 = litVert (intVar k j) neg := by
      rcases h with (h0 | h1) | h2
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    rcases hex with ⟨t, ht⟩
    rcases hlit : h9Lit i t with ⟨lv, neg'⟩
    rw [hlit] at ht
    have hlv_ge : 2 ≤ lv.val := by
      by_contra hlt
      match hlv : lv.val with
      | 0 =>
        unfold copyLitVert at ht; simp only [hlv] at ht
        have := congrArg Fin.val ht
        fin_cases k' <;> (unfold litVert intVar at this; cases neg <;> cases neg' <;> simp at this <;> omega)
      | 1 =>
        unfold copyLitVert at ht; simp only [hlv] at ht
        have := congrArg Fin.val ht
        fin_cases k' <;> (unfold litVert intVar at this; cases neg <;> cases neg' <;> simp at this <;> omega)
      | _ + 2 => omega
    have hsub : lv.val - 2 < 6 := by omega
    have hcopy : copyLitVert k' lv neg' = litVert (intVar k' ⟨lv.val - 2, hsub⟩) neg' := by
      rcases Nat.exists_eq_add_of_le hlv_ge with ⟨n, hn⟩
      have hlv' : lv.val = n + 2 := by omega
      have hn6 : n < 6 := by omega
      unfold copyLitVert
      simp only [hlv', hn6, ↓reduceDIte]
      congr 2
    rw [hcopy] at ht
    have hval := congrArg Fin.val ht
    unfold litVert intVar at hval
    have hk_eq : k' = k := by ext; cases neg <;> cases neg' <;> simp at hval <;> omega
    have hj_eq : lv.val - 2 = j.val := by cases neg <;> cases neg' <;> simp at hval <;> omega
    have hneg_eq : neg' = neg := by cases neg <;> cases neg' <;> simp at hval ⊢ <;> omega
    subst hk_eq; subst hneg_eq
    refine ⟨i, hw_eq, ?_⟩
    cases neg'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (h9PosMask_iff i j).mpr ⟨t, by rw [hlit]; ext <;> simp; omega⟩
    · simp only [↓reduceIte]
      exact (h9NegMask_iff i j).mpr ⟨t, by rw [hlit]; ext <;> simp; omega⟩
  · simp only [hw, ↓reduceDIte, decide_eq_true_eq] at h
    left
    ext
    unfold litVert at h ⊢
    cases neg <;> simp at h ⊢ <;> omega

/-- The two clause neighbors of each of the 6 external literals `(var, neg)` (`var < 3`). -/
def extClauses (var : Fin 3) (neg : Bool) : Fin 90 × Fin 90 :=
  match var.val, neg with
  | 0, false => (clauseVert 0 0, clauseVert 0 1)
  | 0, true  => (clauseVert 1 0, clauseVert 1 1)
  | 1, false => (clauseVert 0 2, clauseVert 1 2)
  | 1, true  => (clauseVert 2 2, clauseVert 3 2)
  | _, false => (clauseVert 2 0, clauseVert 2 1)
  | _, true  => (clauseVert 3 0, clauseVert 3 1)

/-- Every neighbor of an external literal `litVert ⟨var, _⟩ neg` (`var < 3`) is either its
complement literal or one of its two incident clauses in `extClauses`. -/
private theorem adj_extLit_imp (var : Fin 3) (neg : Bool) (w : Fin 90)
    (h : txg3Graph.Adj (litVert ⟨var.val, by omega⟩ neg) w) :
    w = litVert ⟨var.val, by omega⟩ (!neg) ∨
    w = (extClauses var neg).1 ∨ w = (extClauses var neg).2 := by
  change txg3AdjBool (litVert ⟨var.val, by omega⟩ neg) w = true at h
  unfold txg3AdjBool at h
  have hu : ¬ (litVert ⟨var.val, by omega⟩ neg).val < 36 := by
    unfold litVert; dsimp; omega
  simp only [hu, ↓reduceDIte] at h
  by_cases hw : w.val < 36
  · simp only [hw, ↓reduceDIte] at h
    right
    obtain ⟨k', hk'⟩ : ∃ k' : Fin 4, k' = ⟨w.val / 9, by omega⟩ := ⟨_, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin 9, i = ⟨w.val % 9, by omega⟩ := ⟨_, rfl⟩
    have hw_eq : w = clauseVert k' i := by
      ext; unfold clauseVert
      have hk'v : k'.val = w.val / 9 := congrArg Fin.val hk'
      have hiv : i.val = w.val % 9 := congrArg Fin.val hi
      dsimp; omega
    unfold clauseHasVert clauseNbr at h
    simp only [← hk', ← hi, Bool.or_eq_true, beq_iff_eq] at h
    have hex : ∃ t : Fin 3, copyLitVert k' (h9Lit i t).1 (h9Lit i t).2 =
        litVert ⟨var.val, by omega⟩ neg := by
      rcases h with (h0 | h1) | h2
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    rcases hex with ⟨t, ht⟩
    have hne_ext := h9Lit_ne_ext_neg i t
    rcases hlit : h9Lit i t with ⟨lv, neg'⟩
    rw [hlit] at ht hne_ext
    match hlv : lv.val with
    | 0 =>
      have hneg' : neg' = false := by
        cases neg'
        · rfl
        · exfalso; exact hne_ext.1 (by ext <;> simp [hlv])
      subst hneg'
      have hiA : i.val = 0 ∨ i.val = 1 := by
        have hA := (h9HasA_iff i).mpr ⟨t, by rw [hlit]; ext <;> simp [hlv]⟩
        unfold h9HasA at hA
        simpa [Bool.or_eq_true, beq_iff_eq] using hA
      unfold copyLitVert at ht; simp only [hlv] at ht
      have hval := congrArg Fin.val ht
      fin_cases k' <;> fin_cases var <;> cases neg <;>
        (unfold litVert at hval; simp at hval; try omega)
      · rcases hiA with hi0 | hi1
        · left; rw [hw_eq]; ext; unfold extClauses clauseVert; simp [hi0]
        · right; rw [hw_eq]; ext; unfold extClauses clauseVert; simp [hi1]
      · rcases hiA with hi0 | hi1
        · left; rw [hw_eq]; ext; unfold extClauses clauseVert; simp [hi0]
        · right; rw [hw_eq]; ext; unfold extClauses clauseVert; simp [hi1]
      · rcases hiA with hi0 | hi1
        · left; rw [hw_eq]; ext; unfold extClauses clauseVert; simp [hi0]
        · right; rw [hw_eq]; ext; unfold extClauses clauseVert; simp [hi1]
      · rcases hiA with hi0 | hi1
        · left; rw [hw_eq]; ext; unfold extClauses clauseVert; simp [hi0]
        · right; rw [hw_eq]; ext; unfold extClauses clauseVert; simp [hi1]
    | 1 =>
      have hneg' : neg' = false := by
        cases neg'
        · rfl
        · exfalso; exact hne_ext.2 (by ext <;> simp [hlv])
      subst hneg'
      have hiB : i.val = 2 := by
        have hB := (h9HasB_iff i).mpr ⟨t, by rw [hlit]; ext <;> simp [hlv]⟩
        unfold h9HasB at hB
        simpa [beq_iff_eq] using hB
      unfold copyLitVert at ht; simp only [hlv] at ht
      have hval := congrArg Fin.val ht
      fin_cases k' <;> fin_cases var <;> cases neg <;>
        (unfold litVert at hval; simp at hval; try omega)
      · left; rw [hw_eq]; ext; unfold extClauses clauseVert; simp [hiB]
      · right; rw [hw_eq]; ext; unfold extClauses clauseVert; simp [hiB]
      · left; rw [hw_eq]; ext; unfold extClauses clauseVert; simp [hiB]
      · right; rw [hw_eq]; ext; unfold extClauses clauseVert; simp [hiB]
    | n + 2 =>
      have hn : n < 6 := by omega
      unfold copyLitVert at ht; simp only [hlv, hn, ↓reduceDIte] at ht
      have hval := congrArg Fin.val ht
      unfold litVert intVar at hval
      cases neg <;> cases neg' <;> simp at hval <;> omega
  · simp only [hw, ↓reduceDIte, decide_eq_true_eq] at h
    left
    ext
    unfold litVert at h ⊢
    cases neg <;> simp at h ⊢ <;> omega

/-- Explicit 3-neighbor triple for literal vertex `litVert var neg`. -/
def txg3NbrsLit (var : Fin 27) (neg : Bool) : Fin 90 × Fin 90 × Fin 90 :=
  let mate := litVert var (!neg)
  if h3 : var.val < 3 then
    let p := extClauses ⟨var.val, h3⟩ neg
    (mate, p.1, p.2)
  else
    let k : Fin 4 := ⟨(var.val - 3) / 6, by omega⟩
    let j : Fin 6 := ⟨(var.val - 3) % 6, by omega⟩
    let p := if neg then h9NegClauses j else h9PosClauses j
    (mate, clauseVert k p.1, clauseVert k p.2)

/-- Explicit 3-neighbor triple for every vertex `v : Fin 90`. -/
def txg3Nbrs (v : Fin 90) : Fin 90 × Fin 90 × Fin 90 :=
  if hv : v.val < 36 then
    let c : Fin 36 := ⟨v.val, hv⟩
    (clauseNbr c 0, clauseNbr c 1, clauseNbr c 2)
  else
    txg3NbrsLit ⟨(v.val - 36) / 2, by omega⟩ (decide ((v.val - 36) % 2 = 1))

private def nbrsValid (n : Nat) : Bool :=
  if h : n < 90 then
    let v : Fin 90 := ⟨n, h⟩
    let (a, b, c) := txg3Nbrs v
    txg3AdjBool v a && txg3AdjBool v b && txg3AdjBool v c &&
      (a != b) && (a != c) && (b != c)
  else true

private theorem nbrsValid_all : checkPow2 nbrsValid 0 7 = true := by
  rfl

private theorem adj_imp_mem_txg3Nbrs (v w : Fin 90) (h : txg3Graph.Adj v w) :
    w = (txg3Nbrs v).1 ∨ w = (txg3Nbrs v).2.1 ∨ w = (txg3Nbrs v).2.2 := by
  unfold txg3Nbrs
  by_cases hv : v.val < 36
  · simp only [hv, ↓reduceDIte]
    let k : Fin 4 := ⟨v.val / 9, by omega⟩
    let i : Fin 9 := ⟨v.val % 9, by omega⟩
    have hveq : v = clauseVert k i := by ext; unfold clauseVert; dsimp [k, i]; omega
    rw [hveq] at h
    rcases adj_clauseVert_imp k i w h with ⟨t, rfl⟩
    fin_cases t
    · left; unfold clauseNbr; rfl
    · right; left; unfold clauseNbr; rfl
    · right; right; unfold clauseNbr; rfl
  · simp only [hv, ↓reduceDIte]
    obtain ⟨var, hvar_eq⟩ : ∃ var : Fin 27, var = ⟨(v.val - 36) / 2, by omega⟩ := ⟨_, rfl⟩
    obtain ⟨neg, hneg_eq⟩ : ∃ neg : Bool, neg = decide ((v.val - 36) % 2 = 1) := ⟨_, rfl⟩
    simp only [← hvar_eq, ← hneg_eq]
    have hveq : v = litVert var neg := by
      ext; unfold litVert
      have hvv : var.val = (v.val - 36) / 2 := congrArg Fin.val hvar_eq
      dsimp; rw [hvv, hneg_eq]
      by_cases hp : (v.val - 36) % 2 = 1 <;> simp [hp] <;> omega
    unfold txg3NbrsLit
    by_cases h3 : var.val < 3
    · simp only [h3, ↓reduceDIte]
      have hveq' : v = litVert ⟨var.val, by omega⟩ neg := hveq
      rw [hveq'] at h
      exact adj_extLit_imp ⟨var.val, h3⟩ neg w h
    · simp only [h3, ↓reduceDIte]
      let k : Fin 4 := ⟨(var.val - 3) / 6, by omega⟩
      let j : Fin 6 := ⟨(var.val - 3) % 6, by omega⟩
      have hvar : var = intVar k j := by ext; unfold intVar; dsimp [k, j]; omega
      rw [hveq, hvar] at h
      rcases adj_intLit_imp k j neg w h with rfl | ⟨i, rfl, hmask⟩
      · left; simp [hvar]
      · right
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte] at hmask ⊢
          rcases h9PosMask_imp_clauses i j hmask with rfl | rfl
          · left; rfl
          · right; rfl
        · simp only [↓reduceIte] at hmask ⊢
          rcases h9NegMask_imp_clauses i j hmask with rfl | rfl
          · left; rfl
          · right; rfl

/-- `txg3Graph` is 3-regular. -/
theorem txg3Graph_degree (v : Fin 90) : txg3Graph.degree v = 3 := by
  have hok := checkPow2_spec nbrsValid_all (Nat.zero_le v.val) (by omega)
  unfold nbrsValid at hok
  simp only [v.isLt, ↓reduceDIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hac⟩, hbc⟩
  have hnf : txg3Graph.neighborFinset v =
      {(txg3Nbrs v).1, (txg3Nbrs v).2.1, (txg3Nbrs v).2.2} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact adj_imp_mem_txg3Nbrs v w
    · rintro (rfl | rfl | rfl)
      · exact ha
      · exact hb
      · exact hc
  rw [SimpleGraph.degree, hnf]
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

/-! ### Part 5: Independent domination number lower bound `28 ≤ txg3Graph.indepDominationNumber` -/

private def smaskOf (D : Finset (Fin 90)) (k : Fin 4) : Nat :=
  bitPack (fun i => if h : i < 9 then decide (clauseVert k ⟨i, h⟩ ∈ D) else false) 9

private def tvalOf (D : Finset (Fin 90)) (k : Fin 4) : Nat :=
  bitPack (fun j => if h : j < 6 then decide (litVert (intVar k ⟨j, h⟩) false ∈ D) else false) 6

private theorem smaskOf_lt (D : Finset (Fin 90)) (k : Fin 4) : smaskOf D k < 512 := by
  unfold smaskOf; exact bitPack_lt _ 9

private theorem tvalOf_lt (D : Finset (Fin 90)) (k : Fin 4) : tvalOf D k < 64 := by
  unfold tvalOf; exact bitPack_lt _ 6

private theorem testBit_smaskOf (D : Finset (Fin 90)) (k : Fin 4) (i : Fin 9) :
    (smaskOf D k).testBit i.val = decide (clauseVert k i ∈ D) := by
  unfold smaskOf
  rw [testBit_bitPack]
  simp [i.isLt]

private theorem testBit_tvalOf (D : Finset (Fin 90)) (k : Fin 4) (j : Fin 6) :
    (tvalOf D k).testBit j.val = decide (litVert (intVar k j) false ∈ D) := by
  unfold tvalOf
  rw [testBit_bitPack]
  simp [j.isLt]

private theorem testBit_if_nat (b : Bool) (m j : Nat) :
    (if b then m else 0).testBit j = (b && m.testBit j) := by
  cases b <;> simp

private theorem testBit_smaskPos_iff (smask : Nat) (j : Fin 6) :
    (smaskPos smask).testBit j.val = true ↔
      ∃ i : Fin 9, smask.testBit i.val = true ∧ (h9PosMask i).testBit j.val = true := by
  unfold smaskPos
  simp only [Nat.testBit_or, testBit_if_nat, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · intro h
    rcases h with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩
    · exact ⟨6, h6⟩
    · exact ⟨7, h7⟩
    · exact ⟨8, h8⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hi)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hi)))
    · exact Or.inl (Or.inl (Or.inr hi))
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

private theorem testBit_smaskNeg_iff (smask : Nat) (j : Fin 6) :
    (smaskNeg smask).testBit j.val = true ↔
      ∃ i : Fin 9, smask.testBit i.val = true ∧ (h9NegMask i).testBit j.val = true := by
  unfold smaskNeg
  simp only [Nat.testBit_or, testBit_if_nat, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · intro h
    rcases h with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩
    · exact ⟨6, h6⟩
    · exact ⟨7, h7⟩
    · exact ⟨8, h8⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hi)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hi)))
    · exact Or.inl (Or.inl (Or.inr hi))
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

private theorem testBit_lposMask (smask tval : Nat) (j : Fin 6) :
    (lposMask smask tval).testBit j.val =
      (!(smaskPos smask).testBit j.val && ((smaskNeg smask).testBit j.val || tval.testBit j.val)) := by
  unfold lposMask
  have h63 : (63 : Nat).testBit j.val = true := by fin_cases j <;> rfl
  simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, h63]

private theorem testBit_lnegMask (smask tval : Nat) (j : Fin 6) :
    (lnegMask smask tval).testBit j.val =
      (!(smaskNeg smask).testBit j.val && ((smaskPos smask).testBit j.val || !tval.testBit j.val)) := by
  unfold lnegMask
  have h63 : (63 : Nat).testBit j.val = true := by fin_cases j <;> rfl
  simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, h63]

/-- Count of vertices of a variable pair `{+v, -v}` that belong to `D`. -/
def pairCount (D : Finset (Fin 90)) (v : Fin 27) : Nat :=
  (if litVert v false ∈ D then 1 else 0) + (if litVert v true ∈ D then 1 else 0)

/-- Count of vertices in the 21-vertex block of copy `k` belonging to `D`. -/
def blockCount (D : Finset (Fin 90)) (k : Fin 4) : Nat :=
  (∑ i : Fin 9, if clauseVert k i ∈ D then 1 else 0) +
  (∑ j : Fin 6, pairCount D (intVar k j))

private theorem sum_clauses_eq_pop9 (D : Finset (Fin 90)) (k : Fin 4) :
    (∑ i : Fin 9, if clauseVert k i ∈ D then 1 else 0) = pop9 (smaskOf D k) := by
  have hterm : ∀ i : Fin 9,
      (if clauseVert k i ∈ D then (1 : Nat) else 0) =
      (if (smaskOf D k).testBit i.val then 1 else 0) := by
    intro i; rw [testBit_smaskOf]; simp
  simp only [hterm]
  unfold pop9 pop6
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd]
  omega

/-- Key internal-variable lemma: if `intVar k j` is not double-hit by clauses of `D` in copy `k`,
then `pairCount D (intVar k j) ≥ 1`. -/
private theorem intVar_pairCount_ge (D : Finset (Fin 90))
    (hdom : txg3Graph.IsDominating (D : Set (Fin 90))) (k : Fin 4) (j : Fin 6) :
    (if ((smaskPos (smaskOf D k) &&& smaskNeg (smaskOf D k)).testBit j.val) then 0 else 1) ≤
      pairCount D (intVar k j) := by
  rw [Nat.testBit_and]
  by_cases hdead : (smaskPos (smaskOf D k)).testBit j.val = true ∧
      (smaskNeg (smaskOf D k)).testBit j.val = true
  · simp [hdead.1, hdead.2]
  · have hcond : ((smaskPos (smaskOf D k)).testBit j.val &&
        (smaskNeg (smaskOf D k)).testBit j.val) = false := by
      cases h1 : (smaskPos (smaskOf D k)).testBit j.val <;>
      cases h2 : (smaskNeg (smaskOf D k)).testBit j.val <;> simp_all
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hpos : (smaskPos (smaskOf D k)).testBit j.val = true
    · have hneg : (smaskNeg (smaskOf D k)).testBit j.val = false := by
        cases h2 : (smaskNeg (smaskOf D k)).testBit j.val <;> simp_all
      rcases hdom (litVert (intVar k j) true) with hm | ⟨w, hwD, hadj⟩
      · have hm' : litVert (intVar k j) true ∈ D := hm
        unfold pairCount; simp [hm']
      · rcases adj_intLit_imp k j true w hadj with rfl | ⟨i, rfl, hmask⟩
        · have hwD' : litVert (intVar k j) false ∈ D := by simpa using hwD
          unfold pairCount; simp [hwD']
        · exfalso
          have hbit : (smaskOf D k).testBit i.val = true := by
            rw [testBit_smaskOf]; exact decide_eq_true hwD
          have htr := (testBit_smaskNeg_iff (smaskOf D k) j).mpr ⟨i, hbit, hmask⟩
          rw [hneg] at htr; exact Bool.noConfusion htr
    · have hpos' : (smaskPos (smaskOf D k)).testBit j.val = false := by
        cases h1 : (smaskPos (smaskOf D k)).testBit j.val <;> simp_all
      rcases hdom (litVert (intVar k j) false) with hm | ⟨w, hwD, hadj⟩
      · have hm' : litVert (intVar k j) false ∈ D := hm
        unfold pairCount; simp [hm']
      · rcases adj_intLit_imp k j false w hadj with rfl | ⟨i, rfl, hmask⟩
        · have hwD' : litVert (intVar k j) true ∈ D := by simpa using hwD
          unfold pairCount; simp [hwD']
        · exfalso
          have hbit : (smaskOf D k).testBit i.val = true := by
            rw [testBit_smaskOf]; exact decide_eq_true hwD
          have htr := (testBit_smaskPos_iff (smaskOf D k) j).mpr ⟨i, hbit, hmask⟩
          rw [hpos'] at htr; exact Bool.noConfusion htr

private theorem six_sub_pop6_le (b0 b1 b2 b3 b4 b5 : Bool) :
    6 - ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
         (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0)) ≤
    (if b0 then 0 else 1) + ((if b1 then 0 else 1) + ((if b2 then 0 else 1) +
      ((if b3 then 0 else 1) + ((if b4 then 0 else 1) + (if b5 then 0 else 1))))) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private theorem smaskWeight_le_blockCount (D : Finset (Fin 90))
    (hdom : txg3Graph.IsDominating (D : Set (Fin 90))) (k : Fin 4) :
    smaskWeight (smaskOf D k) ≤ blockCount D k := by
  unfold smaskWeight blockCount
  rw [sum_clauses_eq_pop9]
  apply Nat.add_le_add_left
  have hle : ∀ j : Fin 6,
      (if ((smaskPos (smaskOf D k) &&& smaskNeg (smaskOf D k)).testBit j.val) then 0 else 1) ≤
        pairCount D (intVar k j) :=
    fun j => intVar_pairCount_ge D hdom k j
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) (fun j _ => hle j)
  refine le_trans ?_ hsum
  unfold pop6
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ]
  exact six_sub_pop6_le _ _ _ _ _ _

/-- Every clause of copy `k` satisfies `clauseDom` under `(smaskOf D k, aT, bT, tvalOf D k)`. -/
private theorem clauseDom_of_indepDom (D : Finset (Fin 90))
    (hind : txg3Graph.IsIndepSet (D : Set (Fin 90)))
    (hdom : txg3Graph.IsDominating (D : Set (Fin 90))) (k : Fin 4) (i : Fin 9) :
    clauseDom (smaskOf D k) (decide (extA k ∈ D)) (decide (extB k ∈ D))
      (lposMask (smaskOf D k) (tvalOf D k)) (lnegMask (smaskOf D k) (tvalOf D k)) i = true := by
  unfold clauseDom
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
  by_cases hci : clauseVert k i ∈ D
  · left; left; left; left
    rw [testBit_smaskOf]; exact decide_eq_true hci
  · rcases hdom (clauseVert k i) with hm | ⟨w, hwD, hadj⟩
    · exact absurd hm hci
    · rcases adj_clauseVert_imp k i w hadj with ⟨t, rfl⟩
      have hne_ext := h9Lit_ne_ext_neg i t
      rcases hlit : h9Lit i t with ⟨lv, neg⟩
      rw [hlit] at hwD hne_ext
      match hlv : lv.val with
      | 0 =>
        have hneg : neg = false := by
          cases neg
          · rfl
          · exfalso; exact hne_ext.1 (by ext <;> simp [hlv])
        subst hneg
        have heqA : copyLitVert k lv false = extA k := by
          unfold copyLitVert extA; simp [hlv]
        rw [heqA] at hwD
        left; left; left; right
        exact ⟨(h9HasA_iff i).mpr ⟨t, by rw [hlit]; ext <;> simp [hlv]⟩, decide_eq_true hwD⟩
      | 1 =>
        have hneg : neg = false := by
          cases neg
          · rfl
          · exfalso; exact hne_ext.2 (by ext <;> simp [hlv])
        subst hneg
        have heqB : copyLitVert k lv false = extB k := by
          unfold copyLitVert extB; simp [hlv]
        rw [heqB] at hwD
        left; left; right
        exact ⟨(h9HasB_iff i).mpr ⟨t, by rw [hlit]; ext <;> simp [hlv]⟩, decide_eq_true hwD⟩
      | n + 2 =>
        have hn6 : n < 6 := by omega
        let j : Fin 6 := ⟨n, hn6⟩
        have heqV : copyLitVert k lv neg = litVert (intVar k j) neg := by
          unfold copyLitVert; simp [hlv, hn6, j]
        rw [heqV] at hwD
        cases neg
        · left; right
          have hpm : (h9PosMask i).testBit j.val = true :=
            (h9PosMask_iff i j).mpr ⟨t, by rw [hlit]; ext <;> simp [hlv, j]⟩
          have hnotpos : (smaskPos (smaskOf D k)).testBit j.val = false := by
            by_contra htr
            simp only [Bool.not_eq_false] at htr
            rcases (testBit_smaskPos_iff (smaskOf D k) j).mp htr with ⟨i', hi'b, hi'm⟩
            rw [testBit_smaskOf, decide_eq_true_eq] at hi'b
            rcases (h9PosMask_iff i' j).mp hi'm with ⟨t', ht'⟩
            have hadj' := clauseVert_adj_copyLitVert k i' t'
            rw [ht'] at hadj'
            have hclV : copyLitVert k ⟨j.val + 2, by omega⟩ false = litVert (intVar k j) false := by
              unfold copyLitVert; simp [j.isLt]
            rw [hclV] at hadj'
            exact hind hi'b hwD (txg3Graph.ne_of_adj hadj') hadj'
          have htv : (tvalOf D k).testBit j.val = true := by
            rw [testBit_tvalOf]; exact decide_eq_true hwD
          have hlpos : (lposMask (smaskOf D k) (tvalOf D k)).testBit j.val = true := by
            rw [testBit_lposMask, hnotpos, htv]; simp
          intro hzero
          have hbit0 : (h9PosMask i &&& lposMask (smaskOf D k) (tvalOf D k)).testBit j.val = false := by
            rw [hzero]; simp
          rw [Nat.testBit_and, hpm, hlpos] at hbit0
          exact Bool.noConfusion hbit0
        · right
          have hnm : (h9NegMask i).testBit j.val = true :=
            (h9NegMask_iff i j).mpr ⟨t, by rw [hlit]; ext <;> simp [hlv, j]⟩
          have hnotneg : (smaskNeg (smaskOf D k)).testBit j.val = false := by
            by_contra htr
            simp only [Bool.not_eq_false] at htr
            rcases (testBit_smaskNeg_iff (smaskOf D k) j).mp htr with ⟨i', hi'b, hi'm⟩
            rw [testBit_smaskOf, decide_eq_true_eq] at hi'b
            rcases (h9NegMask_iff i' j).mp hi'm with ⟨t', ht'⟩
            have hadj' := clauseVert_adj_copyLitVert k i' t'
            rw [ht'] at hadj'
            have hclV : copyLitVert k ⟨j.val + 2, by omega⟩ true = litVert (intVar k j) true := by
              unfold copyLitVert; simp [j.isLt]
            rw [hclV] at hadj'
            exact hind hi'b hwD (txg3Graph.ne_of_adj hadj') hadj'
          have hnotposD : litVert (intVar k j) false ∉ D := by
            intro hposD
            have hadj' := litVert_adj_neg (intVar k j)
            exact hind hposD hwD (txg3Graph.ne_of_adj hadj') hadj'
          have htv : (tvalOf D k).testBit j.val = false := by
            rw [testBit_tvalOf]; exact decide_eq_false hnotposD
          have hlneg : (lnegMask (smaskOf D k) (tvalOf D k)).testBit j.val = true := by
            rw [testBit_lnegMask, hnotneg, htv]; simp
          intro hzero
          have hbit0 : (h9NegMask i &&& lnegMask (smaskOf D k) (tvalOf D k)).testBit j.val = false := by
            rw [hzero]; simp
          rw [Nat.testBit_and, hnm, hlneg] at hbit0
          exact Bool.noConfusion hbit0

private theorem blockCount_bounds (D : Finset (Fin 90))
    (hind : txg3Graph.IsIndepSet (D : Set (Fin 90)))
    (hdom : txg3Graph.IsDominating (D : Set (Fin 90))) (k : Fin 4) :
    6 ≤ blockCount D k ∧
    (extA k ∉ D → extB k ∉ D → 7 ≤ blockCount D k) ∧
    (extA k ∉ D → (clauseVert k 0 ∈ D ∨ clauseVert k 1 ∈ D) → 7 ≤ blockCount D k) := by
  have hall : allClausesDom (smaskOf D k) (decide (extA k ∈ D)) (decide (extB k ∈ D))
      (tvalOf D k) = true := by
    unfold allClausesDom
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨clauseDom_of_indepDom D hind hdom k 0, clauseDom_of_indepDom D hind hdom k 1⟩,
      clauseDom_of_indepDom D hind hdom k 2⟩, clauseDom_of_indepDom D hind hdom k 3⟩,
      clauseDom_of_indepDom D hind hdom k 4⟩, clauseDom_of_indepDom D hind hdom k 5⟩,
      clauseDom_of_indepDom D hind hdom k 6⟩, clauseDom_of_indepDom D hind hdom k 7⟩,
      clauseDom_of_indepDom D hind hdom k 8⟩
  have ⟨hA, hB, hC⟩ := h9_weight_bounds (smaskOf_lt D k) (tvalOf_lt D k) hall
  have hw := smaskWeight_le_blockCount D hdom k
  refine ⟨le_trans hA hw, ?_, ?_⟩
  · intro ha hb
    exact le_trans (hB (decide_eq_false ha) (decide_eq_false hb)) hw
  · intro ha hhit
    have hbit : ((smaskOf D k).testBit 0 || (smaskOf D k).testBit 1) = true := by
      rw [Bool.or_eq_true]
      rcases hhit with h0 | h1
      · left; exact (testBit_smaskOf D k 0).trans (decide_eq_true h0)
      · right; exact (testBit_smaskOf D k 1).trans (decide_eq_true h1)
    exact le_trans (hC (decide_eq_false ha) hbit) hw

/-- Exact partition of `D.card` into the 3 external variable pairs and the 4 gadget blocks. -/
private theorem card_eq_ext_add_blocks (D : Finset (Fin 90)) :
    D.card = pairCount D 0 + pairCount D 1 + pairCount D 2 +
      blockCount D 0 + blockCount D 1 + blockCount D 2 + blockCount D 3 := by
  have hcard : D.card = ∑ v : Fin 90, if v ∈ D then 1 else 0 := by
    simp
  rw [hcard]
  let f : Fin 90 → Nat := fun v => if v ∈ D then 1 else 0
  let embC : Fin 36 → Fin 90 := fun c => ⟨c.val, by omega⟩
  have hsplit : ∑ v : Fin 90, f v =
      (∑ c : Fin 36, f (embC c)) +
      (∑ v : Fin 27, (f (litVert v false) + f (litVert v true))) := by
    have hbij : (Finset.univ : Finset (Fin 90)) =
        (Finset.univ.image embC) ∪
        ((Finset.univ.image (fun v : Fin 27 => litVert v false)) ∪
         (Finset.univ.image (fun v : Fin 27 => litVert v true))) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_iff, true_and]
      by_cases hx : x.val < 36
      · left; exact ⟨⟨x.val, hx⟩, rfl⟩
      · right
        by_cases hp : (x.val - 36) % 2 = 0
        · left; exact ⟨⟨(x.val - 36) / 2, by omega⟩, by ext; unfold litVert; simp; omega⟩
        · right; exact ⟨⟨(x.val - 36) / 2, by omega⟩, by ext; unfold litVert; simp; omega⟩
    have hd1 : Disjoint
        (Finset.univ.image embC)
        ((Finset.univ.image (fun v : Fin 27 => litVert v false)) ∪
         (Finset.univ.image (fun v : Fin 27 => litVert v true))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union] at hx1 hx2
      rcases hx1 with ⟨c, rfl⟩
      rcases hx2 with ⟨v, hv⟩ | ⟨v, hv⟩ <;>
        (have := congrArg Fin.val hv; unfold litVert embC at this; simp at this; omega)
    have hd2 : Disjoint
        (Finset.univ.image (fun v : Fin 27 => litVert v false))
        (Finset.univ.image (fun v : Fin 27 => litVert v true)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with ⟨v1, rfl⟩; rcases hx2 with ⟨v2, hv⟩
      have := congrArg Fin.val hv; unfold litVert at this; simp at this; omega
    have hinjC : Set.InjOn embC ((Finset.univ : Finset (Fin 36)) : Set (Fin 36)) :=
      fun a _ b _ h => by have := congrArg Fin.val h; exact Fin.ext this
    have hinjP : Set.InjOn (fun v : Fin 27 => litVert v false)
        ((Finset.univ : Finset (Fin 27)) : Set (Fin 27)) :=
      fun a _ b _ h => by have := congrArg Fin.val h; unfold litVert at this; simp at this; ext; omega
    have hinjN : Set.InjOn (fun v : Fin 27 => litVert v true)
        ((Finset.univ : Finset (Fin 27)) : Set (Fin 27)) :=
      fun a _ b _ h => by have := congrArg Fin.val h; unfold litVert at this; simp at this; ext; omega
    rw [hbij, Finset.sum_union hd1, Finset.sum_union hd2,
      Finset.sum_image hinjC, Finset.sum_image hinjP, Finset.sum_image hinjN,
      Finset.sum_add_distrib]
  have hcl : ∑ c : Fin 36, f (embC c) =
      ∑ k : Fin 4, ∑ i : Fin 9, f (clauseVert k i) := by
    rw [← Fintype.sum_prod_type (f := fun p : Fin 4 × Fin 9 => f (clauseVert p.1 p.2))]
    refine (Finset.sum_bij (fun (p : Fin 4 × Fin 9) _ => (⟨9 * p.1.val + p.2.val, by omega⟩ : Fin 36))
      (fun _ _ => Finset.mem_univ _)
      (fun p1 _ p2 _ h => by
        have hv : 9 * p1.1.val + p1.2.val = 9 * p2.1.val + p2.2.val := congrArg Fin.val h
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (fun c _ => ⟨(⟨c.val / 9, by omega⟩, ⟨c.val % 9, by omega⟩), Finset.mem_univ _,
        by ext; dsimp; omega⟩)
      (fun _ _ => rfl)).symm
  have hvar : ∑ v : Fin 27, (f (litVert v false) + f (litVert v true)) =
      (pairCount D 0 + pairCount D 1 + pairCount D 2) +
      ∑ k : Fin 4, ∑ j : Fin 6, pairCount D (intVar k j) := by
    let g : Fin 27 → Nat := fun v => pairCount D v
    change ∑ v : Fin 27, g v =
      (g 0 + g 1 + g 2) + ∑ k : Fin 4, ∑ j : Fin 6, g (intVar k j)
    have hsplit27 : (Finset.univ : Finset (Fin 27)) =
        ({0, 1, 2} : Finset (Fin 27)) ∪
        (Finset.univ.image (fun p : Fin 4 × Fin 6 => intVar p.1 p.2)) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, true_iff, true_and]
      by_cases hv : v.val < 3
      · left
        match hv' : v.val with
        | 0 => left; ext; exact hv'
        | 1 => right; left; ext; exact hv'
        | 2 => right; right; ext; exact hv'
        | _ + 3 => omega
      · right
        exact ⟨(⟨(v.val - 3) / 6, by omega⟩, ⟨(v.val - 3) % 6, by omega⟩),
          by ext; unfold intVar; dsimp; omega⟩
    have hd27 : Disjoint ({0, 1, 2} : Finset (Fin 27))
        (Finset.univ.image (fun p : Fin 4 × Fin 6 => intVar p.1 p.2)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and] at hv1 hv2
      rcases hv2 with ⟨p, rfl⟩
      rcases hv1 with h | h | h <;>
        (have := congrArg Fin.val h; unfold intVar at this; simp at this; try omega)
    rw [hsplit27, Finset.sum_union hd27]
    have h012 : ∑ v ∈ ({0, 1, 2} : Finset (Fin 27)), g v = g 0 + g 1 + g 2 := by
      simp [Finset.sum_insert, add_assoc]
    have himg : ∑ v ∈ Finset.univ.image (fun p : Fin 4 × Fin 6 => intVar p.1 p.2), g v =
        ∑ k : Fin 4, ∑ j : Fin 6, g (intVar k j) := by
      rw [Finset.sum_image, Fintype.sum_prod_type]
      intro p1 _ p2 _ h
      have hv : 3 + 6 * p1.1.val + p1.2.val = 3 + 6 * p2.1.val + p2.2.val := congrArg Fin.val h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rw [h012, himg]
  change ∑ v : Fin 90, f v = _
  rw [hsplit, hcl, hvar]
  simp only [Fin.sum_univ_four, blockCount, f]
  omega

/-- Half-pair lower bound for `(x, y)` (copies 0 and 1) and `(z, ¬y)` (copies 2 and 3). -/
private theorem half_bound (D : Finset (Fin 90))
    (hind : txg3Graph.IsIndepSet (D : Set (Fin 90)))
    (hdom : txg3Graph.IsDominating (D : Set (Fin 90)))
    (vExt : Fin 27) (k0 k1 : Fin 4) (yLit : Fin 90)
    (hk0A : extA k0 = litVert vExt false) (hk1A : extA k1 = litVert vExt true)
    (hk0B : extB k0 = yLit) (hk1B : extB k1 = yLit)
    (hadj0 : ∀ w, txg3Graph.Adj (litVert vExt false) w →
      w = litVert vExt true ∨ w = clauseVert k0 0 ∨ w = clauseVert k0 1)
    (hadj1 : ∀ w, txg3Graph.Adj (litVert vExt true) w →
      w = litVert vExt false ∨ w = clauseVert k1 0 ∨ w = clauseVert k1 1) :
    13 ≤ pairCount D vExt + blockCount D k0 + blockCount D k1 ∧
    (yLit ∉ D → 14 ≤ pairCount D vExt + blockCount D k0 + blockCount D k1) := by
  have ⟨h0A, h0B, h0C⟩ := blockCount_bounds D hind hdom k0
  have ⟨h1A, h1B, h1C⟩ := blockCount_bounds D hind hdom k1
  rw [hk0A, hk0B] at h0B; rw [hk0A] at h0C
  rw [hk1A, hk1B] at h1B; rw [hk1A] at h1C
  have hnotBoth : ¬ (litVert vExt false ∈ D ∧ litVert vExt true ∈ D) := by
    rintro ⟨hp, hn⟩
    have hadj := litVert_adj_neg vExt
    exact hind hp hn (txg3Graph.ne_of_adj hadj) hadj
  constructor
  · by_cases hp : litVert vExt false ∈ D
    · unfold pairCount; simp [hp]; omega
    · by_cases hn : litVert vExt true ∈ D
      · unfold pairCount; simp [hn]; omega
      · have hhit0 : clauseVert k0 0 ∈ D ∨ clauseVert k0 1 ∈ D := by
          rcases hdom (litVert vExt false) with hm | ⟨w, hwD, hadj⟩
          · exact absurd hm hp
          · rcases hadj0 w hadj with rfl | rfl | rfl
            · exact absurd hwD hn
            · exact Or.inl hwD
            · exact Or.inr hwD
        have hhit1 : clauseVert k1 0 ∈ D ∨ clauseVert k1 1 ∈ D := by
          rcases hdom (litVert vExt true) with hm | ⟨w, hwD, hadj⟩
          · exact absurd hm hn
          · rcases hadj1 w hadj with rfl | rfl | rfl
            · exact absurd hwD hp
            · exact Or.inl hwD
            · exact Or.inr hwD
        have := h0C hp hhit0
        have := h1C hn hhit1
        omega
  · intro hy
    by_cases hp : litVert vExt false ∈ D
    · have hn : litVert vExt true ∉ D := fun hn => hnotBoth ⟨hp, hn⟩
      have := h1B hn hy
      unfold pairCount; simp [hp]; omega
    · by_cases hn : litVert vExt true ∈ D
      · have := h0B hp hy
        unfold pairCount; simp [hn]; omega
      · have := h0B hp hy
        have := h1B hn hy
        omega

/-- Every independent dominating set of `txg3Graph` has cardinality at least `28`. -/
theorem txg3Graph_indepDom_card_ge_28 (D : Finset (Fin 90))
    (hind : txg3Graph.IsIndepSet (D : Set (Fin 90)))
    (hdom : txg3Graph.IsDominating (D : Set (Fin 90))) :
    28 ≤ D.card := by
  have ⟨hx13, hx14⟩ := half_bound D hind hdom 0 0 1 (litVert 1 false) rfl rfl rfl rfl
    (fun w h => adj_extLit_imp 0 false w h) (fun w h => adj_extLit_imp 0 true w h)
  have ⟨hz13, hz14⟩ := half_bound D hind hdom 2 2 3 (litVert 1 true) rfl rfl rfl rfl
    (fun w h => adj_extLit_imp 2 false w h) (fun w h => adj_extLit_imp 2 true w h)
  have hnotBothY : ¬ (litVert 1 false ∈ D ∧ litVert 1 true ∈ D) := by
    rintro ⟨hp, hn⟩
    have hadj := litVert_adj_neg 1
    exact hind hp hn (txg3Graph.ne_of_adj hadj) hadj
  rw [card_eq_ext_add_blocks]
  by_cases hyp : litVert 1 false ∈ D
  · have hyn : litVert 1 true ∉ D := fun h => hnotBothY ⟨hyp, h⟩
    have := hz14 hyn
    unfold pairCount at *; simp [hyp] at *; omega
  · by_cases hyn : litVert 1 true ∈ D
    · have := hx14 hyp
      unfold pairCount at *; simp [hyn] at *; omega
    · have := hx14 hyp
      have := hz14 hyn
      omega

/-- Explicit independent dominating set of size `28` in `txg3Graph`. -/
def txg3Witness28List : List (Fin 90) :=
  [10, 13, 15, 17, 36, 39, 41, 43, 44, 47, 48, 51, 52, 56,
   58, 65, 66, 69, 71, 72, 74, 76, 79, 81, 82, 84, 87, 89]

def txg3Witness28 : Finset (Fin 90) := txg3Witness28List.toFinset

private def domWitArr : Array Nat :=
  #[36, 36, 44, 47, 43, 43, 48, 51, 47, 56, 10, 56, 65, 13, 65, 15, 58, 17, 66, 66,
    39, 71, 76, 74, 72, 69, 71, 41, 41, 39, 89, 79, 79, 84, 81, 84, 36, 10, 39, 39,
    41, 41, 43, 43, 44, 44, 47, 47, 48, 48, 51, 51, 52, 52, 10, 13, 56, 10, 58, 17,
    15, 13, 15, 17, 13, 65, 66, 66, 69, 69, 71, 71, 72, 72, 74, 74, 76, 76, 79, 79,
    81, 81, 82, 82, 84, 84, 87, 87, 89, 89]

private def domWit (v : Fin 90) : Fin 90 :=
  let w := domWitArr.getD v.val 0
  if h : w < 90 then ⟨w, h⟩ else 0

private def domWitOk (n : Nat) : Bool :=
  if h : n < 90 then
    let v : Fin 90 := ⟨n, h⟩
    let w := domWit v
    txg3Witness28List.contains w && ((v == w) || txg3AdjBool v w)
  else true

private theorem txg3Witness28_nodup : txg3Witness28List.Nodup := by decide
private theorem txg3Witness28_len : txg3Witness28List.length = 28 := by rfl

private theorem txg3Witness28_indep_bool :
    txg3Witness28List.all (fun u => txg3Witness28List.all (fun v => !txg3AdjBool u v)) = true := by
  rfl

private theorem txg3Witness28_dom_all : checkPow2 domWitOk 0 7 = true := by
  rfl

theorem txg3Witness28_isNIndepDominatingSet :
    txg3Graph.IsNIndepDominatingSet 28 txg3Witness28 := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv _ hadj
    have huL : u ∈ txg3Witness28List := List.mem_toFinset.mp hu
    have hvL : v ∈ txg3Witness28List := List.mem_toFinset.mp hv
    have h1 := List.all_eq_true.mp txg3Witness28_indep_bool u huL
    have h2 := List.all_eq_true.mp h1 v hvL
    change txg3AdjBool u v = true at hadj
    rw [hadj] at h2
    exact Bool.noConfusion h2
  · intro v
    have hok := checkPow2_spec txg3Witness28_dom_all (Nat.zero_le v.val) (by omega)
    unfold domWitOk at hok
    simp only [v.isLt, ↓reduceDIte, Fin.eta, Bool.and_eq_true, List.contains_eq_mem,
      decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨hwL, hv_eq | hadj⟩
    · rw [hv_eq]; exact Or.inl (List.mem_toFinset.mpr hwL)
    · exact Or.inr ⟨domWit v, List.mem_toFinset.mpr hwL, hadj⟩
  · unfold txg3Witness28
    rw [List.toFinset_card_of_nodup txg3Witness28_nodup, txg3Witness28_len]

/-- The independent domination number of `txg3Graph` is `28`. -/
theorem txg3Graph_indepDominationNumber_eq_28 :
    txg3Graph.indepDominationNumber = 28 := by
  unfold SimpleGraph.indepDominationNumber
  have hne : {n : ℕ | ∃ D : Finset (Fin 90), txg3Graph.IsNIndepDominatingSet n D}.Nonempty :=
    ⟨28, txg3Witness28, txg3Witness28_isNIndepDominatingSet⟩
  apply le_antisymm
  · exact Nat.sInf_le ⟨txg3Witness28, txg3Witness28_isNIndepDominatingSet⟩
  · apply le_csInf hne
    rintro n ⟨D, hD⟩
    rw [← hD.card_eq]
    exact txg3Graph_indepDom_card_ge_28 D hD.isIndep hD.isDominating

theorem txg3Graph_indepDominationNumber_ge_28 :
    28 ≤ txg3Graph.indepDominationNumber :=
  txg3Graph_indepDominationNumber_eq_28.ge

/-- `txg3Matching` is a maximal edge matching of `txg3Graph`. -/
theorem txg3Matching_isMaximalEdgeMatching :
    txg3Graph.IsMaximalEdgeMatching txg3Matching := by
  refine ⟨⟨fun e he => txg3Matching_subset_edgeSet he, fun e1 he1 e2 he2 => ?_⟩, ?_⟩
  · by_cases h : e1 = e2
    · exact Or.inl h
    · exact Or.inr (txg3Matching_pairwise_disjoint e1 he1 e2 he2 h)
  · intro e he hnot hM
    obtain ⟨e', he', x, hxe, hxe'⟩ := txg3Matching_maximal e he
    have hdisj := hM.2 e (Finset.mem_insert_self e _) e' (Finset.mem_insert_of_mem he')
    rcases hdisj with rfl | hno
    · exact hnot he'
    · exact hno x ⟨hxe, hxe'⟩

/-- The saturation number of `txg3Graph` is at most `27`. -/
theorem txg3Graph_saturationNumber_le_27 :
    txg3Graph.saturationNumber ≤ 27 :=
  Nat.sInf_le ⟨txg3Matching, txg3Matching_isMaximalEdgeMatching, txg3Matching_card⟩

end SimpleGraph.CubicIndepDomination
