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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Negation-Limited Circuit Complexity: Markov's Exact Theorem

This file formalizes Markov's (1957, 1963) / Fischer's (1974) exact characterization of the
minimum number of NOT gates required in a Boolean DAG circuit over `{const, AND, OR, NOT}`:

1. **Straight-line DAG Boolean circuit model** (`NegGate`, `GateSeq`, `NegCircuit`):
   Wires `0, ..., n - 1` carry the `n` Boolean inputs, each subsequent gate reads previously
   computed wires (allowing arbitrary fan-out / wire sharing), and `notCount` counts the `.not`
   gates.
2. **Monotone completeness** (`exists_extend_monotone`, `exists_extend_monotone_fin`):
   Any monotone Boolean function of the existing wires can be appended to a circuit with zero
   additional NOT gates.
3. **Markov's MSB-to-LSB binary rank extraction** (`exists_extract_negBits`):
   For any monotone function `rank : (Fin n → Bool) → ℕ` strictly bounded by `2 ^ r`, the `r`
   negated binary bits of `rank x` can be computed using `r` NOT gates.
4. **Markov's Inversion Theorem** (`markov_inverter_exists`) and **General Upper Bound**
   (`markov_general_upper_bound`, Markov 1957, §6):
   Both the `n`-bit inverter `allNot n` and every multi-output Boolean function
   `f : (Fin n → Bool) → (Fin m → Bool)` can be computed with at most `Nat.clog 2 (n + 1)`
   NOT gates.
5. **Markov's Alternation Lower Bound** (`markov_alternation_lower_bound`) and **Exact Tightness**
   (`markov_allNot_tight`, `minNotCount_allNot_eq`):
   Along any monotone chain in `(Fin n → Bool)`, a circuit with `r` NOT gates has at most
   `2 ^ r - 1` decreasing steps (`decreaseCount`, counting each step once whenever at least one
   output drops from `1` to `0`, matching Markov 1963, §3); consequently
   `minNotCount (allNot n) = Nat.clog 2 (n + 1)`.
6. **Full Exact Multi-Output Characterization** (`markov_exact_upper_bound`,
   `markov_exact_lower_bound`, `minNotCount_eq_clog_altNum`,
   `minNotCount_eq_zero_iff_monotone`, Markov 1963, Theorem 4.1):
   For *every* multi-output Boolean function `f : (Fin n → Bool) → (Fin m → Bool)`,
   `minNotCount f = Nat.clog 2 (altNum f + 1)`, where `altNum f` is the maximum number of
   decreases of `f` along a monotone chain (extending Markov's 1957 §5.1 single-output formula
   to arbitrary multi-output systems).

*References:*
- A. A. Markov, *On the inversion complexity of a system of functions*, Dokl. Akad. Nauk SSSR
  116(6) (1957), 917–919; English translation in J. ACM 5(4) (1958), 331–334 (exact formula for
  a single output in §5.1; worst-case bounds for systems in §6).
- A. A. Markov, *On the inversion complexity of systems of Boolean functions*, Dokl. Akad. Nauk
  SSSR 150(3) (1963), 477–479; English translation in Soviet Math. Dokl. 4 (1963), 694–696
  (exact formula for arbitrary multi-output systems in Theorem 4.1; chain decrease count in §3).
- M. J. Fischer, *The complexity of negation-limited networks — a brief survey*, Lecture Notes
  in Computer Science 33 (1975), 71–82 (1974).
- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer, 2012, Chapter 10.
-/

@[expose] public section

namespace ComplexityTheory

private lemma bool_eq_true_of_true_le {b : Bool} (h : true ≤ b) : b = true := by
  cases b
  · exact absurd h (by decide)
  · rfl

private lemma decide_le_decide {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    decide P ≤ decide Q := by
  by_cases hp : P
  · simp [hp, h hp]
  · simp [hp]

/-! ## Section 1: Straight-line DAG Boolean Circuit Model -/

/-- A single gate in a straight-line Boolean circuit over `w` available wires. -/
inductive NegGate (w : ℕ) where
  | const (b : Bool) : NegGate w
  | and (i j : Fin w) : NegGate w
  | or (i j : Fin w) : NegGate w
  | not (i : Fin w) : NegGate w

/-- Evaluate a single gate on the current wire assignment. -/
def NegGate.eval {w : ℕ} (g : NegGate w) (wires : Fin w → Bool) : Bool :=
  match g with
  | .const b => b
  | .and i j => wires i && wires j
  | .or i j => wires i || wires j
  | .not i => !wires i

/-- Whether a gate is a negation (`.not`) gate. -/
def NegGate.isNot {w : ℕ} : NegGate w → Bool
  | .not _ => true
  | _ => false

/-- A straight-line sequence of `k` gates over `n` input wires (a DAG Boolean circuit body).
Wire `i < n` is the `i`-th input, and wire `n + j` is the output of gate `j`. -/
inductive GateSeq (n : ℕ) : ℕ → Type where
  | empty : GateSeq n 0
  | snoc {k : ℕ} (prev : GateSeq n k) (g : NegGate (n + k)) : GateSeq n (k + 1)

/-- Evaluate all `n + k` wires of a `GateSeq n k` on input `x : Fin n → Bool`. -/
def GateSeq.evalWire {n : ℕ} : ∀ {k : ℕ}, GateSeq n k → (Fin n → Bool) → (Fin (n + k) → Bool)
  | _, .empty, x => x
  | _, .snoc prev g, x => Fin.snoc (prev.evalWire x) (g.eval (prev.evalWire x))

/-- The number of `.not` gates in a `GateSeq`. -/
def GateSeq.notCount {n : ℕ} : ∀ {k : ℕ}, GateSeq n k → ℕ
  | _, .empty => 0
  | _, .snoc prev g => prev.notCount + if g.isNot then 1 else 0

lemma GateSeq.evalWire_snoc_castSucc {n k : ℕ} (prev : GateSeq n k) (g : NegGate (n + k))
    (x : Fin n → Bool) (i : Fin (n + k)) :
    (GateSeq.snoc prev g).evalWire x i.castSucc = prev.evalWire x i :=
  Fin.snoc_castSucc _ _ _

lemma GateSeq.evalWire_snoc_last {n k : ℕ} (prev : GateSeq n k) (g : NegGate (n + k))
    (x : Fin n → Bool) :
    (GateSeq.snoc prev g).evalWire x (Fin.last (n + k)) = g.eval (prev.evalWire x) :=
  Fin.snoc_last _ _

lemma GateSeq.evalWire_input {n : ℕ} :
    ∀ {k : ℕ} (seq : GateSeq n k) (x : Fin n → Bool) (i : Fin n),
      seq.evalWire x (i.castAdd k) = x i
  | 0, .empty, x, i => by
    have : i.castAdd 0 = i := Fin.ext rfl
    rw [this]
    rfl
  | k + 1, .snoc prev g, x, i => by
    have : i.castAdd (k + 1) = (i.castAdd k).castSucc := Fin.ext rfl
    rw [this, GateSeq.evalWire_snoc_castSucc, prev.evalWire_input x i]

/-- A multi-output DAG Boolean circuit with `n` inputs and `m` outputs. -/
structure NegCircuit (n m : ℕ) where
  numGates : ℕ
  gates : GateSeq n numGates
  outputs : Fin m → Fin (n + numGates)

/-- Evaluate a `NegCircuit n m` on input `x : Fin n → Bool`. -/
def NegCircuit.eval {n m : ℕ} (c : NegCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => c.gates.evalWire x (c.outputs j)

/-- The number of NOT gates used by a `NegCircuit`. -/
def NegCircuit.notCount {n m : ℕ} (c : NegCircuit n m) : ℕ :=
  c.gates.notCount

/-- The `n`-bit coordinatewise negation function `x ↦ (¬x₀, ..., ¬x_{n-1})`. -/
def allNot (n : ℕ) : (Fin n → Bool) → (Fin n → Bool) :=
  fun x i => !x i

/-- The minimum number of NOT gates required to compute `f : (Fin n → Bool) → (Fin m → Bool)`
by a DAG Boolean circuit. -/
noncomputable def minNotCount {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) : ℕ :=
  sInf { r : ℕ | ∃ c : NegCircuit n m, c.eval = f ∧ c.notCount = r }

/-! ## Section 2: Monotone Formulas and Zero-NOT Circuit Extensions -/

/-- A negation-free Boolean expression over `w` wires. -/
inductive MonoExpr (w : ℕ) where
  | const (b : Bool) : MonoExpr w
  | wire (i : Fin w) : MonoExpr w
  | and (e₁ e₂ : MonoExpr w) : MonoExpr w
  | or (e₁ e₂ : MonoExpr w) : MonoExpr w

/-- Evaluate a `MonoExpr w` on a wire assignment. -/
def MonoExpr.eval {w : ℕ} : MonoExpr w → (Fin w → Bool) → Bool
  | .const b, _ => b
  | .wire i, y => y i
  | .and e₁ e₂, y => e₁.eval y && e₂.eval y
  | .or e₁ e₂, y => e₁.eval y || e₂.eval y

/-- Finite conjunction of monotone expressions. -/
def MonoExpr.bigAnd {w : ℕ} : List (MonoExpr w) → MonoExpr w
  | [] => .const true
  | e :: es => .and e (bigAnd es)

/-- Finite disjunction of monotone expressions. -/
def MonoExpr.bigOr {w : ℕ} : List (MonoExpr w) → MonoExpr w
  | [] => .const false
  | e :: es => .or e (bigOr es)

lemma MonoExpr.eval_bigAnd_eq_true {w : ℕ} (l : List (MonoExpr w)) (y : Fin w → Bool) :
    (MonoExpr.bigAnd l).eval y = true ↔ ∀ e ∈ l, e.eval y = true := by
  induction l with
  | nil => simp [bigAnd, eval]
  | cons e es ih => simp [bigAnd, eval, ih]

lemma MonoExpr.eval_bigOr_eq_true {w : ℕ} (l : List (MonoExpr w)) (y : Fin w → Bool) :
    (MonoExpr.bigOr l).eval y = true ↔ ∃ e ∈ l, e.eval y = true := by
  induction l with
  | nil => simp [bigOr, eval]
  | cons e es ih => simp [bigOr, eval, ih]

/-- Every monotone Boolean function on `Fin w → Bool` is represented by a `MonoExpr w`
(via its monotone DNF). -/
lemma exists_monoExpr_of_monotone {w : ℕ} (f : (Fin w → Bool) → Bool) (hf : Monotone f) :
    ∃ e : MonoExpr w, ∀ y, e.eval y = f y := by
  let term : (Fin w → Bool) → MonoExpr w := fun a =>
    MonoExpr.bigAnd (((Finset.univ.filter fun i : Fin w => a i = true).toList).map MonoExpr.wire)
  let e : MonoExpr w :=
    MonoExpr.bigOr (((Finset.univ.filter fun a : Fin w → Bool => f a = true).toList).map term)
  refine ⟨e, fun y => Bool.eq_iff_iff.mpr ?_⟩
  simp only [e, MonoExpr.eval_bigOr_eq_true, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨a, hfa, rfl⟩, hterm⟩
    have hay : a ≤ y := by
      intro i
      cases hai : a i
      · exact Bool.false_le _
      · simp only [term, MonoExpr.eval_bigAnd_eq_true, List.mem_map, Finset.mem_toList,
          Finset.mem_filter, Finset.mem_univ, true_and] at hterm
        have hyi : y i = true := hterm (MonoExpr.wire i) ⟨i, hai, rfl⟩
        rw [hyi]
    have hle := hf hay
    rw [hfa] at hle
    exact bool_eq_true_of_true_le hle
  · intro hfy
    refine ⟨term y, ⟨y, hfy, rfl⟩, ?_⟩
    simp only [term, MonoExpr.eval_bigAnd_eq_true, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rintro _ ⟨i, hyi, rfl⟩
    exact hyi

/-- Compiling any `MonoExpr` on top of an existing `GateSeq` via a wire map `φ` adds zero NOT
gates and preserves all existing wires. -/
lemma exists_extend_monoExpr {n w : ℕ} (e : MonoExpr w) :
    ∀ {k : ℕ} (seq : GateSeq n k) (φ : Fin w → Fin (n + k)),
      ∃ (k' : ℕ) (hk : k ≤ k') (seq' : GateSeq n k') (out : Fin (n + k')),
        seq'.notCount = seq.notCount ∧
        (∀ x (i : Fin (n + k)),
          seq'.evalWire x (i.castLE (Nat.add_le_add_left hk n)) = seq.evalWire x i) ∧
        (∀ x, seq'.evalWire x out = e.eval (fun i => seq.evalWire x (φ i))) := by
  induction e with
  | const b =>
    intro k seq φ
    refine ⟨k + 1, Nat.le_succ k, seq.snoc (.const b), Fin.last (n + k), ?_, ?_, ?_⟩
    · simp [GateSeq.notCount, NegGate.isNot]
    · intro x i
      have : i.castLE (Nat.add_le_add_left (Nat.le_succ k) n) = i.castSucc := Fin.ext rfl
      rw [this, GateSeq.evalWire_snoc_castSucc]
    · intro x
      rw [GateSeq.evalWire_snoc_last]
      rfl
  | wire j =>
    intro k seq φ
    refine ⟨k, le_rfl, seq, φ j, rfl, ?_, ?_⟩
    · intro x i
      have : i.castLE (Nat.add_le_add_left (le_rfl : k ≤ k) n) = i := Fin.ext rfl
      rw [this]
    · intro x
      rfl
  | and e₁ e₂ ih₁ ih₂ =>
    intro k seq φ
    rcases ih₁ seq φ with ⟨k₁, hk₁, seq₁, w₁, hnot₁, hpres₁, heval₁⟩
    rcases ih₂ seq₁ (fun i => (φ i).castLE (Nat.add_le_add_left hk₁ n)) with
      ⟨k₂, hk₂, seq₂, w₂, hnot₂, hpres₂, heval₂⟩
    refine ⟨k₂ + 1, le_trans (le_trans hk₁ hk₂) (Nat.le_succ k₂),
      seq₂.snoc (.and (w₁.castLE (Nat.add_le_add_left hk₂ n)) w₂), Fin.last (n + k₂),
      ?_, ?_, ?_⟩
    · simp [GateSeq.notCount, NegGate.isNot, hnot₂, hnot₁]
    · intro x i
      have h1 : i.castLE (Nat.add_le_add_left (le_trans (le_trans hk₁ hk₂) (Nat.le_succ k₂)) n) =
          ((i.castLE (Nat.add_le_add_left hk₁ n)).castLE (Nat.add_le_add_left hk₂ n)).castSucc :=
        Fin.ext rfl
      rw [h1, GateSeq.evalWire_snoc_castSucc, hpres₂, hpres₁]
    · intro x
      rw [GateSeq.evalWire_snoc_last]
      simp only [NegGate.eval, MonoExpr.eval, hpres₂, heval₁, heval₂]
      congr 2
      funext i
      exact hpres₁ x (φ i)
  | or e₁ e₂ ih₁ ih₂ =>
    intro k seq φ
    rcases ih₁ seq φ with ⟨k₁, hk₁, seq₁, w₁, hnot₁, hpres₁, heval₁⟩
    rcases ih₂ seq₁ (fun i => (φ i).castLE (Nat.add_le_add_left hk₁ n)) with
      ⟨k₂, hk₂, seq₂, w₂, hnot₂, hpres₂, heval₂⟩
    refine ⟨k₂ + 1, le_trans (le_trans hk₁ hk₂) (Nat.le_succ k₂),
      seq₂.snoc (.or (w₁.castLE (Nat.add_le_add_left hk₂ n)) w₂), Fin.last (n + k₂),
      ?_, ?_, ?_⟩
    · simp [GateSeq.notCount, NegGate.isNot, hnot₂, hnot₁]
    · intro x i
      have h1 : i.castLE (Nat.add_le_add_left (le_trans (le_trans hk₁ hk₂) (Nat.le_succ k₂)) n) =
          ((i.castLE (Nat.add_le_add_left hk₁ n)).castLE (Nat.add_le_add_left hk₂ n)).castSucc :=
        Fin.ext rfl
      rw [h1, GateSeq.evalWire_snoc_castSucc, hpres₂, hpres₁]
    · intro x
      rw [GateSeq.evalWire_snoc_last]
      simp only [NegGate.eval, MonoExpr.eval, hpres₂, heval₁, heval₂]
      congr 2
      funext i
      exact hpres₁ x (φ i)

/-- Any monotone Boolean function of the wires of `seq` can be appended to `seq` with zero
additional NOT gates. -/
lemma exists_extend_monotone {n k : ℕ} (seq : GateSeq n k)
    (f : (Fin (n + k) → Bool) → Bool) (hf : Monotone f) :
    ∃ (k' : ℕ) (hk : k ≤ k') (seq' : GateSeq n k') (out : Fin (n + k')),
      seq'.notCount = seq.notCount ∧
      (∀ x (i : Fin (n + k)),
        seq'.evalWire x (i.castLE (Nat.add_le_add_left hk n)) = seq.evalWire x i) ∧
      (∀ x, seq'.evalWire x out = f (seq.evalWire x)) := by
  rcases exists_monoExpr_of_monotone f hf with ⟨e, he⟩
  rcases exists_extend_monoExpr e seq id with ⟨k', hk, seq', out, hnot, hpres, heval⟩
  exact ⟨k', hk, seq', out, hnot, hpres, fun x => by rw [heval x, he]; rfl⟩

/-- Any family of `m` monotone Boolean functions of the wires of `seq` can be appended to `seq`
simultaneously with zero additional NOT gates. -/
lemma exists_extend_monotone_fin {n k : ℕ} (seq : GateSeq n k) (m : ℕ)
    (f : Fin m → (Fin (n + k) → Bool) → Bool) (hf : ∀ j, Monotone (f j)) :
    ∃ (k' : ℕ) (hk : k ≤ k') (seq' : GateSeq n k') (outs : Fin m → Fin (n + k')),
      seq'.notCount = seq.notCount ∧
      (∀ x (i : Fin (n + k)),
        seq'.evalWire x (i.castLE (Nat.add_le_add_left hk n)) = seq.evalWire x i) ∧
      (∀ x j, seq'.evalWire x (outs j) = f j (seq.evalWire x)) := by
  induction m with
  | zero =>
    refine ⟨k, le_rfl, seq, Fin.elim0, rfl, ?_, fun _ j => Fin.elim0 j⟩
    intro x i
    have : i.castLE (Nat.add_le_add_left (le_rfl : k ≤ k) n) = i := Fin.ext rfl
    rw [this]
  | succ m ih =>
    rcases ih (fun j => f j.castSucc) (fun j => hf j.castSucc) with
      ⟨k₁, hk₁, seq₁, outs₁, hnot₁, hpres₁, heval₁⟩
    let fLast : (Fin (n + k₁) → Bool) → Bool :=
      fun y => f (Fin.last m) (fun i => y (i.castLE (Nat.add_le_add_left hk₁ n)))
    have hfLast : Monotone fLast := fun y₁ y₂ hy =>
      hf (Fin.last m) (fun i => hy (i.castLE (Nat.add_le_add_left hk₁ n)))
    rcases exists_extend_monotone seq₁ fLast hfLast with
      ⟨k₂, hk₂, seq₂, outLast, hnot₂, hpres₂, heval₂⟩
    refine ⟨k₂, le_trans hk₁ hk₂, seq₂,
      Fin.snoc (fun j => (outs₁ j).castLE (Nat.add_le_add_left hk₂ n)) outLast,
      hnot₂.trans hnot₁, ?_, ?_⟩
    · intro x i
      have hcast : i.castLE (Nat.add_le_add_left (le_trans hk₁ hk₂) n) =
          (i.castLE (Nat.add_le_add_left hk₁ n)).castLE (Nat.add_le_add_left hk₂ n) := Fin.ext rfl
      rw [hcast, hpres₂, hpres₁]
    · intro x j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.snoc_last, heval₂]
        simp only [fLast]
        congr 1
        funext i
        exact hpres₁ x i
      · intro j₀
        rw [Fin.snoc_castSucc, hpres₂, heval₁]

/-! ## Section 3: Markov's MSB-to-LSB Binary Rank Extraction (`r` NOT Gates) -/

/-- The integer value reconstructed from `t` negated top binary bits of an `r`-bit number:
`u s = false` contributes `2 ^ (r - 1 - s)` and `u s = true` contributes `0`. -/
def prefixVal (r t : ℕ) (u : Fin t → Bool) : ℕ :=
  ∑ s : Fin t, if u s then 0 else 2 ^ (r - 1 - s.val)

/-- `prefixVal` is antitone in the negated bit vector `u`: flipping a negated bit from `false`
to `true` can only decrease `prefixVal`. -/
lemma prefixVal_antitone {r t : ℕ} {u u' : Fin t → Bool} (hu : u ≤ u') :
    prefixVal r t u' ≤ prefixVal r t u := by
  unfold prefixVal
  refine Finset.sum_le_sum fun s _ => ?_
  have hs := hu s
  cases hu1 : u s <;> cases hu2 : u' s
  · exact le_rfl
  · exact Nat.zero_le _
  · rw [hu1, hu2] at hs
    exact absurd (bool_eq_true_of_true_le hs) (by decide)
  · exact le_rfl

/-- The `j`-th binary bit of `w : ℕ`, expressed as a threshold test on `w % 2 ^ (j + 1)`. -/
def rankBit (w j : ℕ) : Bool :=
  decide (2 ^ j ≤ w % 2 ^ (j + 1))

lemma prefixVal_negBits (r : ℕ) :
    ∀ {t : ℕ}, t ≤ r → ∀ {w : ℕ}, w < 2 ^ r →
      prefixVal r t (fun s => !(rankBit w (r - 1 - s.val))) = w - w % 2 ^ (r - t)
  | 0, _, w, hw => by
    simp only [prefixVal, Finset.univ_eq_empty, Finset.sum_empty, Nat.sub_zero]
    rw [Nat.mod_eq_of_lt hw, Nat.sub_self]
  | t + 1, ht, w, hw => by
    have ht' : t ≤ r := Nat.le_of_succ_le ht
    have ih := prefixVal_negBits r ht' hw
    unfold prefixVal at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    set j := r - 1 - t with hj_def
    have hr_t : r - t = j + 1 := by omega
    have hr_t1 : r - (t + 1) = j := by omega
    rw [hr_t, hr_t1]
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
    have hmod_lt : w % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt w (Nat.two_pow_pos _)
    have hmod_le : w % 2 ^ (j + 1) ≤ w := Nat.mod_le w _
    have hmod_mod : w % 2 ^ j = (w % 2 ^ (j + 1)) % 2 ^ j := by
      have hdvd : 2 ^ j ∣ 2 ^ (j + 1) := ⟨2, by rw [pow_succ]⟩
      exact (Nat.mod_mod_of_dvd w hdvd).symm
    simp only [rankBit, Bool.not_eq_true', decide_eq_false_iff_not, not_le]
    split_ifs with hlt
    · have : w % 2 ^ j = w % 2 ^ (j + 1) := by
        rw [hmod_mod, Nat.mod_eq_of_lt hlt]
      rw [this, Nat.add_zero]
    · push Not at hlt
      have hsub_lt : w % 2 ^ (j + 1) - 2 ^ j < 2 ^ j := by omega
      have : w % 2 ^ j = w % 2 ^ (j + 1) - 2 ^ j := by
        rw [hmod_mod]
        have h1 : w % 2 ^ (j + 1) = (w % 2 ^ (j + 1) - 2 ^ j) + 2 ^ j := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      omega

lemma prefixVal_negBits_full {r w : ℕ} (hw : w < 2 ^ r) :
    prefixVal r r (fun s => !(rankBit w (r - 1 - s.val))) = w := by
  rw [prefixVal_negBits r le_rfl hw, Nat.sub_self, pow_zero, Nat.mod_one, Nat.sub_zero]

lemma rankBit_eq_decide_prefixVal {r t w : ℕ} (ht : t < r) (hw : w < 2 ^ r) :
    rankBit w (r - 1 - t) =
      decide (prefixVal r t (fun s => !(rankBit w (r - 1 - s.val))) + 2 ^ (r - 1 - t) ≤ w) := by
  rw [prefixVal_negBits r (Nat.le_of_lt ht) hw]
  set j := r - 1 - t
  have hr_t : r - t = j + 1 := by omega
  rw [hr_t]
  have hmod_le : w % 2 ^ (j + 1) ≤ w := Nat.mod_le w _
  simp only [rankBit, decide_eq_decide]
  omega

/-- **Markov's MSB-to-LSB binary rank extraction**: for any monotone `rank : (Fin n → Bool) → ℕ`
with `∀ x, rank x < 2 ^ r`, there is a `GateSeq` using exactly `r` NOT gates and `r` wires `u`
whose negated-bit `prefixVal` recovers `rank x` for every input `x`. -/
theorem exists_extract_negBits {n r : ℕ} (rank : (Fin n → Bool) → ℕ)
    (hrank_mono : Monotone rank) (hrank_lt : ∀ x, rank x < 2 ^ r) :
    ∃ (k : ℕ) (seq : GateSeq n k) (u : Fin r → Fin (n + k)),
      seq.notCount = r ∧
      (∀ x, prefixVal r r (fun s => seq.evalWire x (u s)) = rank x) := by
  have hloop : ∀ t : ℕ, t ≤ r →
      ∃ (k : ℕ) (seq : GateSeq n k) (u : Fin t → Fin (n + k)),
        seq.notCount = t ∧
        (∀ x (s : Fin t), seq.evalWire x (u s) = !(rankBit (rank x) (r - 1 - s.val))) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨0, .empty, Fin.elim0, rfl, fun _ s => Fin.elim0 s⟩
    | succ t ih =>
      intro ht
      rcases ih (Nat.le_of_succ_le ht) with ⟨k, seq, u, hnot, hu⟩
      let g : (Fin (n + k) → Bool) → Bool := fun y =>
        decide (prefixVal r t (fun s => y (u s)) + 2 ^ (r - 1 - t) ≤
          rank (fun i => y (i.castAdd k)))
      have hg_mono : Monotone g := by
        intro y₁ y₂ hy
        simp only [g]
        have hp : prefixVal r t (fun s => y₂ (u s)) ≤ prefixVal r t (fun s => y₁ (u s)) :=
          prefixVal_antitone (fun s => hy (u s))
        have hr : rank (fun i => y₁ (i.castAdd k)) ≤ rank (fun i => y₂ (i.castAdd k)) :=
          hrank_mono (fun i => hy (i.castAdd k))
        by_cases h1 : prefixVal r t (fun s => y₁ (u s)) + 2 ^ (r - 1 - t) ≤
            rank (fun i => y₁ (i.castAdd k))
        · have h2 : prefixVal r t (fun s => y₂ (u s)) + 2 ^ (r - 1 - t) ≤
              rank (fun i => y₂ (i.castAdd k)) := by omega
          simp [h1, h2]
        · simp [h1]
      rcases exists_extend_monotone seq g hg_mono with
        ⟨k₁, hk₁, seq₁, bitWire, hnot₁, hpres₁, heval₁⟩
      let seq₂ : GateSeq n (k₁ + 1) := seq₁.snoc (.not bitWire)
      let u₂ : Fin (t + 1) → Fin (n + (k₁ + 1)) :=
        Fin.snoc (fun s => ((u s).castLE (Nat.add_le_add_left hk₁ n)).castSucc) (Fin.last (n + k₁))
      refine ⟨k₁ + 1, seq₂, u₂, ?_, ?_⟩
      · simp [seq₂, GateSeq.notCount, NegGate.isNot, hnot₁, hnot]
      · intro x s
        refine Fin.lastCases ?_ ?_ s
        · simp only [u₂, Fin.snoc_last, Fin.val_last, seq₂, GateSeq.evalWire_snoc_last,
            NegGate.eval, heval₁, g]
          have harg1 : (fun s : Fin t => seq.evalWire x (u s)) =
              (fun s : Fin t => !(rankBit (rank x) (r - 1 - s.val))) := by
            funext s'; exact hu x s'
          have harg2 : (fun i : Fin n => seq.evalWire x (i.castAdd k)) = x := by
            funext i; exact seq.evalWire_input x i
          rw [harg1, harg2, ← rankBit_eq_decide_prefixVal (Nat.lt_of_succ_le ht) (hrank_lt x)]
        · intro s₀
          simp only [u₂, Fin.snoc_castSucc, Fin.val_castSucc, seq₂, GateSeq.evalWire_snoc_castSucc]
          rw [hpres₁, hu x s₀]
  rcases hloop r le_rfl with ⟨k, seq, u, hnot, hu⟩
  refine ⟨k, seq, u, hnot, fun x => ?_⟩
  have hfun : (fun s : Fin r => seq.evalWire x (u s)) =
      (fun s : Fin r => !(rankBit (rank x) (r - 1 - s.val))) := by
    funext s; exact hu x s
  rw [hfun, prefixVal_negBits_full (hrank_lt x)]

/-! ## Section 4: Markov's Inversion Theorem and General Upper Bound -/

/-- Hamming weight of a Boolean vector `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Hamming weight of `x : Fin n → Bool` excluding coordinate `i`. -/
def hammingWeightWithout {n : ℕ} (i : Fin n) (x : Fin n → Bool) : ℕ :=
  ((Finset.univ.erase i).filter fun j : Fin n => x j = true).card

lemma hammingWeight_mono {n : ℕ} : Monotone (hammingWeight (n := n)) := by
  intro x y hxy
  unfold hammingWeight
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hle := hxy i
  rw [hi] at hle
  exact bool_eq_true_of_true_le hle

lemma hammingWeightWithout_mono {n : ℕ} (i : Fin n) :
    Monotone (hammingWeightWithout (n := n) i) := by
  intro x y hxy
  unfold hammingWeightWithout
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
  refine ⟨hj.1, ?_⟩
  have hle := hxy j
  rw [hj.2] at hle
  exact bool_eq_true_of_true_le hle

lemma hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  calc hammingWeight x
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

lemma hammingWeight_eq_without_add {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    hammingWeight x = hammingWeightWithout i x + if x i then 1 else 0 := by
  unfold hammingWeight hammingWeightWithout
  have hfilter : (Finset.univ.erase i).filter (fun j : Fin n => x j = true) =
      (Finset.univ.filter (fun j : Fin n => x j = true)).erase i := by
    ext j
    simp [and_comm]
  rw [hfilter]
  cases hxi : x i
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [Finset.erase_eq_of_notMem]
    simp [hxi]
  · simp only [↓reduceIte]
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n => x j = true) := by simp [hxi]
    exact (Finset.card_erase_add_one hmem).symm

/-- **Markov's Inversion Theorem (1957)**: For every `n : ℕ`, the `n`-bit coordinatewise negation
`allNot n` is computed by a DAG Boolean circuit using at most `Nat.clog 2 (n + 1)` NOT gates. -/
theorem markov_inverter_exists (n : ℕ) :
    ∃ c : NegCircuit n n, c.eval = allNot n ∧ c.notCount ≤ Nat.clog 2 (n + 1) := by
  set r := Nat.clog 2 (n + 1)
  have hlt : ∀ x : Fin n → Bool, hammingWeight x < 2 ^ r := fun x =>
    Nat.lt_of_le_of_lt (hammingWeight_le x) (Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
      (Nat.le_pow_clog (by decide : 1 < 2) (n + 1)))
  rcases exists_extract_negBits (hammingWeight (n := n)) hammingWeight_mono hlt with
    ⟨k, seq, u, hnot, hu⟩
  let invFn : Fin n → (Fin (n + k) → Bool) → Bool := fun i y =>
    decide (prefixVal r r (fun s => y (u s)) ≤
      hammingWeightWithout i (fun j => y (j.castAdd k)))
  have hinv_mono : ∀ i, Monotone (invFn i) := by
    intro i y₁ y₂ hy
    simp only [invFn]
    have hp : prefixVal r r (fun s => y₂ (u s)) ≤ prefixVal r r (fun s => y₁ (u s)) :=
      prefixVal_antitone (fun s => hy (u s))
    have hw : hammingWeightWithout i (fun j => y₁ (j.castAdd k)) ≤
        hammingWeightWithout i (fun j => y₂ (j.castAdd k)) :=
      hammingWeightWithout_mono i (fun j => hy (j.castAdd k))
    by_cases h1 : prefixVal r r (fun s => y₁ (u s)) ≤
        hammingWeightWithout i (fun j => y₁ (j.castAdd k))
    · have h2 : prefixVal r r (fun s => y₂ (u s)) ≤
          hammingWeightWithout i (fun j => y₂ (j.castAdd k)) := by omega
      simp [h1, h2]
    · simp [h1]
  rcases exists_extend_monotone_fin seq n invFn hinv_mono with
    ⟨k', _, seq', outs, hnot', _, heval'⟩
  refine ⟨⟨k', seq', outs⟩, ?_, ?_⟩
  · funext x i
    simp only [NegCircuit.eval, allNot, heval', invFn]
    have harg : (fun j : Fin n => seq.evalWire x (j.castAdd k)) = x := by
      funext j; exact seq.evalWire_input x j
    rw [hu x, harg, hammingWeight_eq_without_add i x]
    cases x i <;> simp
  · simp [NegCircuit.notCount, hnot', hnot]

/-- **Markov's General Upper Bound (1957)**: Every multi-output Boolean function
`f : (Fin n → Bool) → (Fin m → Bool)` is computed by a DAG Boolean circuit using at most
`Nat.clog 2 (n + 1)` NOT gates. -/
theorem markov_general_upper_bound {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    ∃ c : NegCircuit n m, c.eval = f ∧ c.notCount ≤ Nat.clog 2 (n + 1) := by
  rcases markov_inverter_exists n with ⟨inv, hinv_eval, hinv_not⟩
  let k := inv.numGates
  let seq := inv.gates
  let dnfFn : Fin m → (Fin (n + k) → Bool) → Bool := fun j y =>
    decide (∃ a : Fin n → Bool, f a j = true ∧
      ∀ i : Fin n, (if a i then y (i.castAdd k) else y (inv.outputs i)) = true)
  have hdnf_mono : ∀ j, Monotone (dnfFn j) := by
    intro j y₁ y₂ hy
    refine decide_le_decide ?_
    rintro ⟨a, hfa, ha⟩
    refine ⟨a, hfa, fun i => ?_⟩
    have hai := ha i
    cases h : a i
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hai ⊢
      have hle := hy (inv.outputs i)
      rw [hai] at hle
      exact bool_eq_true_of_true_le hle
    · simp only [h, ↓reduceIte] at hai ⊢
      have hle := hy (i.castAdd k)
      rw [hai] at hle
      exact bool_eq_true_of_true_le hle
  rcases exists_extend_monotone_fin seq m dnfFn hdnf_mono with
    ⟨k', _, seq', outs, hnot', _, heval'⟩
  refine ⟨⟨k', seq', outs⟩, ?_, ?_⟩
  · funext x j
    simp only [NegCircuit.eval, heval', dnfFn]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq]
    have hinv_i : ∀ i : Fin n, seq.evalWire x (inv.outputs i) = !x i := fun i =>
      congr_fun (congr_fun hinv_eval x) i
    constructor
    · rintro ⟨a, hfa, ha⟩
      have hax : a = x := by
        funext i
        have hai := ha i
        rw [seq.evalWire_input x i, hinv_i i] at hai
        cases h1 : a i <;> cases h2 : x i <;> simp [h1, h2] at hai ⊢
      rw [← hax]
      exact hfa
    · intro hfx
      refine ⟨x, hfx, fun i => ?_⟩
      rw [seq.evalWire_input x i, hinv_i i]
      cases x i <;> simp
  · simpa [NegCircuit.notCount, hnot'] using hinv_not

/-! ## Section 5: Markov's Alternation Lower Bound and Exact Tightness -/

/-- The number of decreasing (non-monotone) steps of `f` along a chain `chain`, counting each
step once whenever at least one output coordinate drops from `true` to `false` (Markov 1963, §3). -/
def decreaseCount {n m L : ℕ} (f : (Fin n → Bool) → (Fin m → Bool))
    (chain : Fin (L + 1) → (Fin n → Bool)) : ℕ :=
  (Finset.univ.filter fun j : Fin L =>
    ¬ ∀ i : Fin m, f (chain j.castSucc) i ≤ f (chain j.succ) i).card

/-- Telescoping balance between rises (`false → true`) and drops (`true → false`) in any
Boolean sequence `v : Fin (L + 1) → Bool`. -/
lemma bool_rises_balance :
    ∀ {L : ℕ} (v : Fin (L + 1) → Bool),
      (if v (Fin.last L) then 1 else 0) +
        (Finset.univ.filter fun j : Fin L => v j.castSucc = true ∧ v j.succ = false).card =
      (if v 0 then 1 else 0) +
        (Finset.univ.filter fun j : Fin L => v j.castSucc = false ∧ v j.succ = true).card
  | 0, v => by
    have h0 : Fin.last 0 = (0 : Fin 1) := Fin.ext rfl
    rw [h0]
    simp
  | L + 1, v => by
    let v' : Fin (L + 1) → Bool := fun i => v i.castSucc
    have ih := bool_rises_balance v'
    have hcard_split : ∀ (P : Fin (L + 1) → Prop) [DecidablePred P],
        (Finset.univ.filter P).card =
          (Finset.univ.filter fun j : Fin L => P j.castSucc).card +
          if P (Fin.last L) then 1 else 0 := by
      intro P _
      rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
    have hD := hcard_split (fun j : Fin (L + 1) => v j.castSucc = true ∧ v j.succ = false)
    have hR := hcard_split (fun j : Fin (L + 1) => v j.castSucc = false ∧ v j.succ = true)
    have hsucc : ∀ j : Fin L, j.castSucc.succ = j.succ.castSucc := fun _ => Fin.ext rfl
    have hlast_succ : (Fin.last L).succ = Fin.last (L + 1) := Fin.ext rfl
    have h0 : (0 : Fin (L + 2)) = (0 : Fin (L + 1)).castSucc := Fin.ext rfl
    simp only [hsucc, hlast_succ] at hD hR
    rw [hD, hR, h0]
    change (if v (Fin.last (L + 1)) then 1 else 0) +
      ((Finset.univ.filter fun j : Fin L => v' j.castSucc = true ∧ v' j.succ = false).card +
        if v (Fin.last L).castSucc = true ∧ v (Fin.last (L + 1)) = false then 1 else 0) =
      (if v' 0 then 1 else 0) +
      ((Finset.univ.filter fun j : Fin L => v' j.castSucc = false ∧ v' j.succ = true).card +
        if v (Fin.last L).castSucc = false ∧ v (Fin.last (L + 1)) = true then 1 else 0)
    have hv'_last : v' (Fin.last L) = v (Fin.last L).castSucc := rfl
    rw [hv'_last] at ih
    cases h1 : v (Fin.last L).castSucc <;> cases h2 : v (Fin.last (L + 1)) <;>
      simp [h1] at ih ⊢ <;> omega

/-- In any Boolean sequence `v : Fin (L + 1) → Bool`, the number of rises (`false → true`)
exceeds the number of drops (`true → false`) by at most `1`. -/
lemma bool_rises_le_drops_add_one {L : ℕ} (v : Fin (L + 1) → Bool) :
    (Finset.univ.filter fun j : Fin L => v j.castSucc = false ∧ v j.succ = true).card ≤
      (Finset.univ.filter fun j : Fin L => v j.castSucc = true ∧ v j.succ = false).card + 1 := by
  have hbal := bool_rises_balance v
  cases h1 : v 0 <;> cases h2 : v (Fin.last L) <;> simp [h1, h2] at hbal <;> omega

/-- The set of steps along `chain` where at least one wire of `seq` decreases. -/
def wireDecreases {n k L : ℕ} (seq : GateSeq n k) (chain : Fin (L + 1) → (Fin n → Bool)) :
    Finset (Fin L) :=
  Finset.univ.filter fun j : Fin L =>
    ¬ ∀ w : Fin (n + k), seq.evalWire (chain j.castSucc) w ≤ seq.evalWire (chain j.succ) w

/-- Inductive core of Markov's lower bound: along any monotone chain, a `GateSeq` with `r` NOT
gates has at most `2 ^ r - 1` steps where any wire decreases. -/
lemma card_wireDecreases_le {n L : ℕ} :
    ∀ {k : ℕ} (seq : GateSeq n k) (chain : Fin (L + 1) → (Fin n → Bool)),
      Monotone chain → (wireDecreases seq chain).card ≤ 2 ^ seq.notCount - 1
  | 0, .empty, chain, hchain => by
    suffices wireDecreases .empty chain = ∅ by simp [this]
    ext j
    simp only [wireDecreases, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_not]
    exact fun i => hchain (Nat.le_succ j.val) i
  | k + 1, .snoc prev g, chain, hchain => by
    have ih := card_wireDecreases_le prev chain hchain
    cases g with
    | const b =>
      have hsub : wireDecreases (prev.snoc (.const b)) chain ⊆ wireDecreases prev chain := by
        intro j hj
        simp only [wireDecreases, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        intro hle
        apply hj
        intro w
        refine Fin.lastCases ?_ ?_ w
        · simp [GateSeq.evalWire_snoc_last, NegGate.eval]
        · intro w₀
          simp only [GateSeq.evalWire_snoc_castSucc]
          exact hle w₀
      calc (wireDecreases (prev.snoc (.const b)) chain).card
          ≤ (wireDecreases prev chain).card := Finset.card_le_card hsub
        _ ≤ 2 ^ prev.notCount - 1 := ih
        _ = 2 ^ (prev.snoc (.const b)).notCount - 1 := by simp [GateSeq.notCount, NegGate.isNot]
    | and a b =>
      have hsub : wireDecreases (prev.snoc (.and a b)) chain ⊆ wireDecreases prev chain := by
        intro j hj
        simp only [wireDecreases, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        intro hle
        apply hj
        intro w
        refine Fin.lastCases ?_ ?_ w
        · dsimp only [GateSeq.evalWire]
          rw [Fin.snoc_last, Fin.snoc_last]
          simp only [NegGate.eval]
          have ha := hle a
          have hb := hle b
          cases ha1 : prev.evalWire (chain j.castSucc) a <;>
            cases hb1 : prev.evalWire (chain j.castSucc) b <;>
            cases ha2 : prev.evalWire (chain j.succ) a <;>
            cases hb2 : prev.evalWire (chain j.succ) b <;>
            rw [ha1, ha2] at ha <;> rw [hb1, hb2] at hb <;>
            first | exact absurd (bool_eq_true_of_true_le ha) (by decide)
                  | exact absurd (bool_eq_true_of_true_le hb) (by decide)
                  | decide
        · intro w₀
          dsimp only [GateSeq.evalWire]
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hle w₀
      calc (wireDecreases (prev.snoc (.and a b)) chain).card
          ≤ (wireDecreases prev chain).card := Finset.card_le_card hsub
        _ ≤ 2 ^ prev.notCount - 1 := ih
        _ = 2 ^ (prev.snoc (.and a b)).notCount - 1 := by simp [GateSeq.notCount, NegGate.isNot]
    | or a b =>
      have hsub : wireDecreases (prev.snoc (.or a b)) chain ⊆ wireDecreases prev chain := by
        intro j hj
        simp only [wireDecreases, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        intro hle
        apply hj
        intro w
        refine Fin.lastCases ?_ ?_ w
        · dsimp only [GateSeq.evalWire]
          rw [Fin.snoc_last, Fin.snoc_last]
          simp only [NegGate.eval]
          have ha := hle a
          have hb := hle b
          cases ha1 : prev.evalWire (chain j.castSucc) a <;>
            cases hb1 : prev.evalWire (chain j.castSucc) b <;>
            cases ha2 : prev.evalWire (chain j.succ) a <;>
            cases hb2 : prev.evalWire (chain j.succ) b <;>
            rw [ha1, ha2] at ha <;> rw [hb1, hb2] at hb <;>
            first | exact absurd (bool_eq_true_of_true_le ha) (by decide)
                  | exact absurd (bool_eq_true_of_true_le hb) (by decide)
                  | decide
        · intro w₀
          dsimp only [GateSeq.evalWire]
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hle w₀
      calc (wireDecreases (prev.snoc (.or a b)) chain).card
          ≤ (wireDecreases prev chain).card := Finset.card_le_card hsub
        _ ≤ 2 ^ prev.notCount - 1 := ih
        _ = 2 ^ (prev.snoc (.or a b)).notCount - 1 := by simp [GateSeq.notCount, NegGate.isNot]
    | not w =>
      let v : Fin (L + 1) → Bool := fun t => prev.evalWire (chain t) w
      let R : Finset (Fin L) :=
        Finset.univ.filter fun j : Fin L => v j.castSucc = false ∧ v j.succ = true
      let D : Finset (Fin L) :=
        Finset.univ.filter fun j : Fin L => v j.castSucc = true ∧ v j.succ = false
      have hD_sub : D ⊆ wireDecreases prev chain := by
        intro j hj
        simp only [D, v, wireDecreases, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        intro hle
        have hw := hle w
        rw [hj.1, hj.2] at hw
        exact absurd (bool_eq_true_of_true_le hw) (by decide)
      have hsub : wireDecreases (prev.snoc (.not w)) chain ⊆ wireDecreases prev chain ∪ R := by
        intro j hj
        simp only [wireDecreases, R, v, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj ⊢
        by_cases hprev : ∀ u : Fin (n + k),
            prev.evalWire (chain j.castSucc) u ≤ prev.evalWire (chain j.succ) u
        · right
          have hnotle : ¬ ((!prev.evalWire (chain j.castSucc) w) ≤
              (!prev.evalWire (chain j.succ) w)) := by
            intro hnw
            apply hj
            intro u
            refine Fin.lastCases ?_ ?_ u
            · dsimp only [GateSeq.evalWire]
              rw [Fin.snoc_last, Fin.snoc_last]
              exact hnw
            · intro u₀
              dsimp only [GateSeq.evalWire]
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hprev u₀
          cases h1 : prev.evalWire (chain j.castSucc) w <;>
            cases h2 : prev.evalWire (chain j.succ) w
          · rw [h1, h2] at hnotle; exact absurd le_rfl hnotle
          · exact ⟨rfl, rfl⟩
          · rw [h1, h2] at hnotle; exact absurd (Bool.false_le _) hnotle
          · rw [h1, h2] at hnotle; exact absurd le_rfl hnotle
        · exact Or.inl hprev
      have hR_le : R.card ≤ D.card + 1 := bool_rises_le_drops_add_one v
      have hD_le : D.card ≤ (wireDecreases prev chain).card := Finset.card_le_card hD_sub
      have hpow_pos : 1 ≤ 2 ^ prev.notCount := Nat.one_le_pow _ _ (by decide)
      have hnot_eq : (prev.snoc (.not w)).notCount = prev.notCount + 1 := by
        simp [GateSeq.notCount, NegGate.isNot]
      rw [hnot_eq, pow_succ]
      have hcard : (wireDecreases (prev.snoc (.not w)) chain).card ≤
          (wireDecreases prev chain).card + R.card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      omega

/-- **Markov's Alternation Lower Bound (1957/1963)**: Along any monotone chain in
`(Fin n → Bool)`, a multi-output circuit `c` with `r` NOT gates can have at most `2 ^ r - 1`
decreasing steps (`decreaseCount`, as in Markov 1963, §3). -/
theorem markov_alternation_lower_bound {n m L : ℕ} (c : NegCircuit n m)
    (chain : Fin (L + 1) → (Fin n → Bool)) (hchain : Monotone chain) :
    decreaseCount c.eval chain ≤ 2 ^ c.notCount - 1 := by
  have hsub :
      (Finset.univ.filter fun j : Fin L =>
        ¬ ∀ i : Fin m, c.eval (chain j.castSucc) i ≤ c.eval (chain j.succ) i) ⊆
        wireDecreases c.gates chain := by
    intro j hj
    simp only [wireDecreases, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    intro hle
    exact hj (fun i => hle (c.outputs i))
  exact le_trans (Finset.card_le_card hsub) (card_wireDecreases_le c.gates chain hchain)

/-- Logarithmic form of Markov's alternation lower bound: any circuit computing `f` requires at
least `Nat.clog 2 (decreaseCount f chain + 1)` NOT gates along every monotone chain. -/
theorem clog_decreaseCount_le_notCount {n m L : ℕ} (c : NegCircuit n m)
    (chain : Fin (L + 1) → (Fin n → Bool)) (hchain : Monotone chain) :
    Nat.clog 2 (decreaseCount c.eval chain + 1) ≤ c.notCount := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have h := markov_alternation_lower_bound c chain hchain
  have hpos : 1 ≤ 2 ^ c.notCount := Nat.one_le_pow _ _ (by decide)
  omega

/-- The standard length-`n` monotone chain `0^n < 1 0^{n-1} < ... < 1^n` in `Fin n → Bool`. -/
def stdChain (n : ℕ) : Fin (n + 1) → (Fin n → Bool) :=
  fun k i => decide (i.val < k.val)

lemma stdChain_monotone (n : ℕ) : Monotone (stdChain n) := by
  intro k₁ k₂ hk i
  exact decide_le_decide (fun h => lt_of_lt_of_le h hk)

lemma decreaseCount_allNot_stdChain (n : ℕ) :
    decreaseCount (allNot n) (stdChain n) = n := by
  unfold decreaseCount
  have hfilter :
      (Finset.univ.filter fun j : Fin n =>
        ¬ ∀ i : Fin n, allNot n (stdChain n j.castSucc) i ≤ allNot n (stdChain n j.succ) i) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro hle
    have hj := hle j
    simp only [allNot, stdChain, Fin.val_castSucc, Fin.val_succ, lt_self_iff_false,
      decide_false, Bool.not_false, Nat.lt_succ_self, decide_true, Bool.not_true] at hj
    exact absurd hj (by decide)
  rw [hfilter, Finset.card_univ, Fintype.card_fin]

/-- **Markov's Exact Lower Bound for Inversion (`allNot`)**: Any DAG Boolean circuit computing
`allNot n` uses at least `Nat.clog 2 (n + 1)` NOT gates. -/
theorem markov_allNot_tight (n : ℕ) (c : NegCircuit n n) (hc : c.eval = allNot n) :
    Nat.clog 2 (n + 1) ≤ c.notCount := by
  have h := clog_decreaseCount_le_notCount c (stdChain n) (stdChain_monotone n)
  rwa [hc, decreaseCount_allNot_stdChain] at h

/-- **Exact Inversion Complexity (`allNot`)**: The minimum number of NOT gates required to
compute `allNot n` is *exactly* `Nat.clog 2 (n + 1)`. -/
theorem minNotCount_allNot_eq (n : ℕ) :
    minNotCount (allNot n) = Nat.clog 2 (n + 1) := by
  apply le_antisymm
  · rcases markov_inverter_exists n with ⟨c, hceval, hcnot⟩
    exact le_trans (Nat.sInf_le ⟨c, hceval, rfl⟩) hcnot
  · refine le_csInf ?_ ?_
    · rcases markov_inverter_exists n with ⟨c, hceval, _⟩
      exact ⟨c.notCount, c, hceval, rfl⟩
    · rintro r ⟨c, hceval, rfl⟩
      exact markov_allNot_tight n c hceval

/-! ## Section 6: Markov's (1963) Full Exact Characterization for Multi-Output Boolean Functions -/

lemma hammingWeight_lt_of_lt {n : ℕ} {x y : Fin n → Bool} (h : x < y) :
    hammingWeight x < hammingWeight y := by
  rcases lt_iff_le_and_ne.mp h with ⟨hle, hne⟩
  have hsub : (Finset.univ.filter fun i : Fin n => x i = true) ⊂
      (Finset.univ.filter fun i : Fin n => y i = true) := by
    rw [Finset.ssubset_iff_of_subset]
    · have hex : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      rcases hex with ⟨i, hi⟩
      refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hli := hle i
        cases hx : x i <;> cases hy : y i
        · exact absurd (hx.trans hy.symm) hi
        · rfl
        · rw [hx, hy] at hli; exact absurd (bool_eq_true_of_true_le hli) (by decide)
        · exact absurd (hx.trans hy.symm) hi
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hli := hle i
        cases hx : x i <;> cases hy : y i
        · exact absurd (hx.trans hy.symm) hi
        · decide
        · rw [hx, hy] at hli; exact absurd (bool_eq_true_of_true_le hli) (by decide)
        · exact absurd (hx.trans hy.symm) hi
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hli := hle i
      rw [hi] at hli
      exact bool_eq_true_of_true_le hli
  exact Finset.card_lt_card hsub

/-- The maximum number of decreases of `f` along any monotone chain ending at `x`. -/
def decreaseRank {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun y : Fin n → Bool => (∀ i, y i ≤ x i) ∧ y ≠ x).attach.sup
    fun ⟨y, hy⟩ =>
      have hlt : y < x := lt_iff_le_and_ne.mpr (Finset.mem_filter.mp hy).2
      have : hammingWeight y < hammingWeight x := hammingWeight_lt_of_lt hlt
      decreaseRank f y + if ¬ ∀ i : Fin m, f y i ≤ f x i then 1 else 0
termination_by hammingWeight x

lemma decreaseRank_eq {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) (x : Fin n → Bool) :
    decreaseRank f x =
      (Finset.univ.filter fun y : Fin n → Bool => (∀ i, y i ≤ x i) ∧ y ≠ x).sup
        (fun y => decreaseRank f y + if ¬ ∀ i : Fin m, f y i ≤ f x i then 1 else 0) := by
  rw [decreaseRank]
  apply le_antisymm
  · refine Finset.sup_le fun ⟨y, hy⟩ _ => ?_
    exact Finset.le_sup
      (f := fun y => decreaseRank f y + if ¬ ∀ i : Fin m, f y i ≤ f x i then 1 else 0) hy
  · refine Finset.sup_le fun y hy => ?_
    exact Finset.le_sup
      (f := fun p : { y // y ∈ Finset.univ.filter
          (fun y : Fin n → Bool => (∀ i, y i ≤ x i) ∧ y ≠ x) } =>
        decreaseRank f p.1 + if ¬ ∀ i : Fin m, f p.1 i ≤ f x i then 1 else 0)
      (Finset.mem_attach _ ⟨y, hy⟩)

/-- The alternation number (maximum number of decreases along any monotone chain) of `f`. -/
def altNum {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) : ℕ :=
  decreaseRank f (fun _ => true)

lemma decreaseRank_mono {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    Monotone (decreaseRank f) := by
  intro y x hyx
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · exact le_rfl
  · rw [decreaseRank_eq f x]
    have hmem : y ∈ Finset.univ.filter (fun z : Fin n → Bool => (∀ i, z i ≤ x i) ∧ z ≠ x) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun i => (le_of_lt hlt) i, ne_of_lt hlt⟩
    exact le_trans (Nat.le_add_right _ _)
      (Finset.le_sup
        (f := fun z => decreaseRank f z + if ¬ ∀ i : Fin m, f z i ≤ f x i then 1 else 0) hmem)

lemma decreaseRank_lt_step {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool))
    {y x : Fin n → Bool} (hyx : y ≤ x) (hdec : ¬ (f y ≤ f x)) :
    decreaseRank f y + 1 ≤ decreaseRank f x := by
  have hne : y ≠ x := fun h => hdec (by rw [h])
  have hdec' : ¬ ∀ i : Fin m, f y i ≤ f x i := hdec
  rw [decreaseRank_eq f x]
  have hmem : y ∈ Finset.univ.filter (fun z : Fin n → Bool => (∀ i, z i ≤ x i) ∧ z ≠ x) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun i => hyx i, hne⟩
  simpa [hdec'] using
    Finset.le_sup
      (f := fun z => decreaseRank f z + if ¬ ∀ i : Fin m, f z i ≤ f x i then 1 else 0) hmem

lemma decreaseRank_le_altNum {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) (x : Fin n → Bool) :
    decreaseRank f x ≤ altNum f :=
  decreaseRank_mono f (fun _ => Bool.le_true _)

lemma decreaseRank_le_hammingWeight {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    ∀ x : Fin n → Bool, decreaseRank f x ≤ hammingWeight x := by
  intro x
  have hstrong : ∀ w : ℕ, ∀ x : Fin n → Bool, hammingWeight x = w →
      decreaseRank f x ≤ hammingWeight x := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro x hx
      rw [decreaseRank_eq]
      refine Finset.sup_le fun y hy => ?_
      have hlt : y < x := lt_iff_le_and_ne.mpr (Finset.mem_filter.mp hy).2
      have hwy : hammingWeight y < hammingWeight x := hammingWeight_lt_of_lt hlt
      have hdy : decreaseRank f y ≤ hammingWeight y := ih (hammingWeight y) (hx ▸ hwy) y rfl
      split_ifs <;> omega
  exact hstrong (hammingWeight x) x rfl

lemma altNum_le {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    altNum f ≤ n :=
  le_trans (decreaseRank_le_hammingWeight f _) (hammingWeight_le _)

lemma decreaseCount_le_decreaseRank {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    ∀ {L : ℕ} (chain : Fin (L + 1) → (Fin n → Bool)),
      Monotone chain → decreaseCount f chain ≤ decreaseRank f (chain (Fin.last L))
  | 0, chain, _ => by
    simp [decreaseCount]
  | L + 1, chain, hchain => by
    let chain' : Fin (L + 1) → (Fin n → Bool) := fun i => chain i.castSucc
    have hchain' : Monotone chain' := fun i j hij => hchain hij
    have ih := decreaseCount_le_decreaseRank f chain' hchain'
    unfold decreaseCount at ih ⊢
    rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
    have hsucc : ∀ j : Fin L, j.castSucc.succ = j.succ.castSucc := fun _ => Fin.ext rfl
    have hlast_succ : (Fin.last L).succ = Fin.last (L + 1) := Fin.ext rfl
    simp only [hsucc, hlast_succ]
    have hle : chain (Fin.last L).castSucc ≤ chain (Fin.last (L + 1)) :=
      hchain (Nat.le_succ L)
    by_cases hdec : ∀ i : Fin m, f (chain (Fin.last L).castSucc) i ≤ f (chain (Fin.last (L + 1))) i
    · rw [if_neg (not_not.mpr hdec), Nat.add_zero]
      exact le_trans ih (decreaseRank_mono f hle)
    · rw [if_pos hdec]
      have hstep := decreaseRank_lt_step f hle hdec
      exact le_trans (Nat.add_le_add_right ih 1) hstep

lemma exists_chain_decreaseCount_eq_decreaseRank {n m : ℕ}
    (f : (Fin n → Bool) → (Fin m → Bool)) :
    ∀ x : Fin n → Bool, ∃ (L : ℕ) (chain : Fin (L + 1) → (Fin n → Bool)),
      Monotone chain ∧ chain (Fin.last L) = x ∧ decreaseCount f chain = decreaseRank f x := by
  have hstrong : ∀ w : ℕ, ∀ x : Fin n → Bool, hammingWeight x = w →
      ∃ (L : ℕ) (chain : Fin (L + 1) → (Fin n → Bool)),
        Monotone chain ∧ chain (Fin.last L) = x ∧ decreaseCount f chain = decreaseRank f x := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro x hx
      by_cases h0 : decreaseRank f x = 0
      · refine ⟨0, fun _ => x, fun _ _ _ => le_rfl, rfl, ?_⟩
        simp [decreaseCount, h0]
      · set S : Finset (Fin n → Bool) :=
          Finset.univ.filter fun y : Fin n → Bool => (∀ i, y i ≤ x i) ∧ y ≠ x
        have hS_ne : S.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply h0
          rw [decreaseRank_eq]
          change S.sup _ = 0
          rw [hempty, Finset.sup_empty]
          rfl
        let g : (Fin n → Bool) → ℕ :=
          fun y => decreaseRank f y + if ¬ ∀ i : Fin m, f y i ≤ f x i then 1 else 0
        rcases Finset.exists_mem_eq_sup S hS_ne g with ⟨y, hyS, hsup⟩
        have hlt : y < x := lt_iff_le_and_ne.mpr (Finset.mem_filter.mp hyS).2
        have hwy : hammingWeight y < hammingWeight x := hammingWeight_lt_of_lt hlt
        rcases ih (hammingWeight y) (hx ▸ hwy) y rfl with ⟨L, chain, hmono, hlast, hcnt⟩
        refine ⟨L + 1, Fin.snoc chain x, ?_, Fin.snoc_last _ _, ?_⟩
        · intro i j hij
          revert i hij
          refine Fin.lastCases ?_ ?_ j
          · intro i _
            refine Fin.lastCases ?_ ?_ i
            · exact le_rfl
            · intro i₀
              rw [Fin.snoc_castSucc, Fin.snoc_last]
              exact le_trans (hlast ▸ hmono (Fin.le_last i₀)) (le_of_lt hlt)
          · intro j₀ i
            refine Fin.lastCases ?_ ?_ i
            · intro hij
              exfalso
              exact absurd hij (not_le_of_gt (Fin.castSucc_lt_last j₀))
            · intro i₀ hij
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hmono (Fin.castSucc_le_castSucc_iff.mp hij)
        · unfold decreaseCount at hcnt ⊢
          rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
          have hsucc : ∀ j : Fin L, j.castSucc.succ = j.succ.castSucc := fun _ => Fin.ext rfl
          have hlast_succ : (Fin.last L).succ = Fin.last (L + 1) := Fin.ext rfl
          simp only [hsucc, hlast_succ, Fin.snoc_castSucc, Fin.snoc_last, hlast]
          rw [hcnt, decreaseRank_eq f x]
          exact hsup.symm
  exact fun x => hstrong (hammingWeight x) x rfl

/-- **Markov's Exact Upper Bound (1963, Theorem 4.1)**: Every multi-output Boolean function `f` is
computed by a DAG Boolean circuit using at most `Nat.clog 2 (altNum f + 1)` NOT gates
(generalizing Markov 1957, §5.1 from single-output functions to systems). -/
theorem markov_exact_upper_bound {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    ∃ c : NegCircuit n m, c.eval = f ∧ c.notCount ≤ Nat.clog 2 (altNum f + 1) := by
  set r := Nat.clog 2 (altNum f + 1)
  have hlt : ∀ x : Fin n → Bool, decreaseRank f x < 2 ^ r := fun x =>
    Nat.lt_of_le_of_lt (decreaseRank_le_altNum f x) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_pow_clog (by decide : 1 < 2) (altNum f + 1)))
  rcases exists_extract_negBits (decreaseRank f) (decreaseRank_mono f) hlt with
    ⟨k, seq, u, hnot, hu⟩
  let outFn : Fin m → (Fin (n + k) → Bool) → Bool := fun j y =>
    decide (∃ z : Fin n → Bool, (∀ i, z i ≤ y (i.castAdd k)) ∧ f z j = true ∧
      prefixVal r r (fun s => y (u s)) ≤ decreaseRank f z)
  have hout_mono : ∀ j, Monotone (outFn j) := by
    intro j y₁ y₂ hy
    refine decide_le_decide ?_
    rintro ⟨z, hzx, hfz, hdz⟩
    have hp : prefixVal r r (fun s => y₂ (u s)) ≤ prefixVal r r (fun s => y₁ (u s)) :=
      prefixVal_antitone (fun s => hy (u s))
    exact ⟨z, fun i => le_trans (hzx i) (hy (i.castAdd k)), hfz, le_trans hp hdz⟩
  rcases exists_extend_monotone_fin seq m outFn hout_mono with
    ⟨k', _, seq', outs, hnot', _, heval'⟩
  refine ⟨⟨k', seq', outs⟩, ?_, ?_⟩
  · funext x j
    simp only [NegCircuit.eval, heval', outFn]
    rw [hu x]
    simp only [seq.evalWire_input]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨z, hzx, hfz, hdz⟩
      by_contra hfx
      have hfx_false : f x j = false := Bool.eq_false_iff.mpr hfx
      have hdec : ¬ (f z ≤ f x) := by
        intro hle
        have h := hle j
        rw [hfz, hfx_false] at h
        exact absurd (bool_eq_true_of_true_le h) (by decide)
      have hstep := decreaseRank_lt_step f hzx hdec
      omega
    · intro hfx
      exact ⟨x, fun _ => le_rfl, hfx, le_rfl⟩
  · simp [NegCircuit.notCount, hnot', hnot]

/-- **Markov's Exact Lower Bound (1963, Theorem 4.1)**: Every multi-output DAG Boolean circuit `c`
uses at least `Nat.clog 2 (altNum c.eval + 1)` NOT gates. -/
theorem markov_exact_lower_bound {n m : ℕ} (c : NegCircuit n m) :
    Nat.clog 2 (altNum c.eval + 1) ≤ c.notCount := by
  rcases exists_chain_decreaseCount_eq_decreaseRank c.eval (fun _ => true) with
    ⟨L, chain, hmono, _, hcnt⟩
  have h := clog_decreaseCount_le_notCount c chain hmono
  rwa [hcnt] at h

/-- **Markov's Exact Characterization Theorem for Systems (1963, Theorem 4.1)**: For *every*
multi-output Boolean function `f : (Fin n → Bool) → (Fin m → Bool)`, the minimum number of NOT
gates required in a DAG circuit computing `f` equals `Nat.clog 2 (altNum f + 1)`, where `altNum f`
is the maximum decrease count along a monotone chain (Markov 1963, §3; extending Markov 1957, §5.1
for a single output). -/
theorem minNotCount_eq_clog_altNum {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    minNotCount f = Nat.clog 2 (altNum f + 1) := by
  apply le_antisymm
  · rcases markov_exact_upper_bound f with ⟨c, hceval, hcnot⟩
    exact le_trans (Nat.sInf_le ⟨c, hceval, rfl⟩) hcnot
  · refine le_csInf ?_ ?_
    · rcases markov_exact_upper_bound f with ⟨c, hceval, _⟩
      exact ⟨c.notCount, c, hceval, rfl⟩
    · rintro r ⟨c, hceval, rfl⟩
      rw [← hceval]
      exact markov_exact_lower_bound c

/-- Zero NOT gates suffice to compute `f` if and only if `f` is monotone. -/
theorem minNotCount_eq_zero_iff_monotone {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)) :
    minNotCount f = 0 ↔ Monotone f := by
  rw [minNotCount_eq_clog_altNum]
  constructor
  · intro h y x hyx
    have halt : altNum f = 0 := by
      have hle : altNum f + 1 ≤ 2 ^ 0 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega)
      omega
    by_contra hdec
    have h1 := decreaseRank_lt_step f hyx hdec
    have h2 := decreaseRank_le_altNum f x
    omega
  · intro hf
    have halt : altNum f = 0 := by
      rcases exists_chain_decreaseCount_eq_decreaseRank f (fun _ => true) with
        ⟨L, chain, hmono, _, hcnt⟩
      unfold altNum
      rw [← hcnt]
      unfold decreaseCount
      suffices h : (Finset.univ.filter fun j : Fin L =>
          ¬ ∀ i : Fin m, f (chain j.castSucc) i ≤ f (chain j.succ) i) = ∅ by
        rw [h, Finset.card_empty]
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      exact fun i => hf (hmono (Nat.le_succ j.val)) i
    simp [halt]

end ComplexityTheory
