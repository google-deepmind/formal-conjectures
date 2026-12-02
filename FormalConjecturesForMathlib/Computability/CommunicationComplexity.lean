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

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Prod
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Lattice.Nat

/-!
# Deterministic Two-Party Communication Complexity

This file formalizes the foundational theory of Yao's (1979) deterministic two-party communication
complexity, including combinatorial rectangle partitions, the fooling set method, the
Mehlhorn–Schmidt (1982) log-rank lower bound, and exact tight complexity characterizations for
Equality (`EQ_n`) and Set Disjointness (`DISJ_n`):

1. **Deterministic Two-Party Communication Protocols** (`CommProtocol`, `CommProtocol.eval`,
   `CommProtocol.depth`, `CommProtocol.leafCount`, `CommProtocol.Computes`, `minCommDepth`):
   Binary protocol trees in which Alice and Bob alternately exchange single bits until reaching a
   leaf labeled by the common output value, with `P.leafCount ≤ 2 ^ P.depth`.
2. **Combinatorial Rectangles & Monochromatic Partition** (`IsRectangle`, `IsMonochromatic`,
   `Transcript`, `CommProtocol.leafRect`, `protocol_monochromatic_partition`,
   `monochromatic_cover_lower_bound`):
   Every deterministic protocol `P` computing `f` partitions `α × β` into at most
   `P.leafCount ≤ 2 ^ P.depth` pairwise-disjoint `f`-monochromatic combinatorial rectangles.
3. **Fooling Set Method** (`IsFoolingSet`, `foolingSet_card_le_leafCount`,
   `foolingSet_card_le_two_pow_depth`, `foolingSet_depth_lower_bound`,
   `foolingSet_strict_lower_bound_of_exists_ne`):
   No two distinct elements of a fooling set can share a leaf rectangle, yielding
   `Nat.clog 2 S.card ≤ P.depth` and the sharpened `S.card + 1 ≤ P.leafCount` bound when an input
   with a different function value exists.
4. **Mehlhorn–Schmidt (1982) Log-Rank Lower Bound** (`commMatrix`, `commMatrixRank`,
   `commMatrix_rank_le_trueLeafCount`, `log_rank_lower_bound`):
   For `f : α → β → Bool` over any field `K`, the `0`/`1` communication matrix decomposes into a
   sum of `P.trueLeafCount` rank-at-most-one outer-product matrices, yielding
   `commMatrixRank K f ≤ P.trueLeafCount ≤ 2 ^ P.depth` and
   `Nat.clog 2 (commMatrixRank K f) ≤ P.depth`.
5. **Exact Tight Bounds for Equality (`EQ_n`) and Set Disjointness (`DISJ_n`)**
   (`eqFunc`, `disjFunc`, `commMatrixRank_eqFunc`, `commMatrixRank_disjFunc`,
   `eq_comm_depth_lower_bound`, `eq_comm_depth_lower_bound_pos`, `eq_comm_depth_upper_bound`,
   `minCommDepth_eqFunc`, `disj_comm_depth_lower_bound`, `disj_comm_depth_lower_bound_pos`,
   `disj_comm_depth_upper_bound`, `minCommDepth_disjFunc`):
   Both `EQ_n` and `DISJ_n` have full communication matrix rank `2 ^ n` over every field,
   deterministic communication complexity `0` for `n = 0`, and exact deterministic communication
   complexity `n + 1` for every `n ≥ 1`.

*References:*
- A. C.-C. Yao, *Some complexity questions related to distributive computing*, Proc. 11th ACM
  Symposium on Theory of Computing (STOC), 1979, pp. 209–213.
- K. Mehlhorn and E. M. Schmidt, *Las Vegas is better than determinism in VLSI and distributed
  computing*, Proc. 14th ACM Symposium on Theory of Computing (STOC), 1982, pp. 330–337.
- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997.
- A. Rao and A. Yehudayoff, *Communication Complexity and Applications*, Cambridge University
  Press, 2020.
-/

@[expose] public section

namespace ComplexityTheory

/-! ## Section 1: Deterministic Two-Party Communication Protocols (Yao 1979) -/

/-- A deterministic two-party communication protocol (Yao 1979) for Alice with input in `α`,
Bob with input in `β`, and common output in `γ`.

At an internal node `.alice msg left right`, Alice sends the bit `msg x`: the protocol branches to
`left` if `msg x = false` and to `right` if `msg x = true`. Symmetrically, `.bob msg left right`
branches on Bob's bit `msg y`. At `.leaf out`, both parties output `out`. -/
inductive CommProtocol (α β γ : Type*) where
  | leaf (out : γ) : CommProtocol α β γ
  | alice (msg : α → Bool) (left right : CommProtocol α β γ) : CommProtocol α β γ
  | bob (msg : β → Bool) (left right : CommProtocol α β γ) : CommProtocol α β γ

namespace CommProtocol

/-- Evaluate a deterministic two-party communication protocol on inputs `x : α` and `y : β`. -/
def eval {α β γ : Type*} : CommProtocol α β γ → α → β → γ
  | .leaf out, _, _ => out
  | .alice msg left right, x, y => if msg x then right.eval x y else left.eval x y
  | .bob msg left right, x, y => if msg y then right.eval x y else left.eval x y

/-- The worst-case communication cost (tree depth / maximum number of bits exchanged) of a
protocol. -/
def depth {α β γ : Type*} : CommProtocol α β γ → ℕ
  | .leaf _ => 0
  | .alice _ left right => 1 + max left.depth right.depth
  | .bob _ left right => 1 + max left.depth right.depth

/-- The number of leaves of a protocol tree. -/
def leafCount {α β γ : Type*} : CommProtocol α β γ → ℕ
  | .leaf _ => 1
  | .alice _ left right => left.leafCount + right.leafCount
  | .bob _ left right => left.leafCount + right.leafCount

/-- The number of leaves labeled `true` in a Boolean-valued protocol tree. -/
def trueLeafCount {α β : Type*} : CommProtocol α β Bool → ℕ
  | .leaf b => if b then 1 else 0
  | .alice _ left right => left.trueLeafCount + right.trueLeafCount
  | .bob _ left right => left.trueLeafCount + right.trueLeafCount

/-- Predicate asserting that protocol `P` computes the two-party function `f : α → β → γ` on all
input pairs. -/
def Computes {α β γ : Type*} (P : CommProtocol α β γ) (f : α → β → γ) : Prop :=
  ∀ x y, P.eval x y = f x y

/-- Every protocol tree has at least one leaf. -/
theorem leafCount_pos {α β γ : Type*} (P : CommProtocol α β γ) : 0 < P.leafCount := by
  induction P with
  | leaf _ => exact Nat.zero_lt_one
  | alice _ _ _ ihl _ =>
    simp only [leafCount]
    omega
  | bob _ _ _ ihl _ =>
    simp only [leafCount]
    omega

/-- A binary protocol tree of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth {α β γ : Type*} (P : CommProtocol α β γ) :
    P.leafCount ≤ 2 ^ P.depth := by
  induction P with
  | leaf _ => simp [leafCount, depth]
  | alice _ left right ihl ihr =>
    simp only [leafCount, depth, Nat.pow_add, Nat.pow_one]
    have hl : 2 ^ left.depth ≤ 2 ^ max left.depth right.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hr : 2 ^ right.depth ≤ 2 ^ max left.depth right.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    omega
  | bob _ left right ihl ihr =>
    simp only [leafCount, depth, Nat.pow_add, Nat.pow_one]
    have hl : 2 ^ left.depth ≤ 2 ^ max left.depth right.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hr : 2 ^ right.depth ≤ 2 ^ max left.depth right.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    omega

/-- The number of `true`-labeled leaves never exceeds the total number of leaves. -/
theorem trueLeafCount_le_leafCount {α β : Type*} (P : CommProtocol α β Bool) :
    P.trueLeafCount ≤ P.leafCount := by
  induction P with
  | leaf b => cases b <;> simp [trueLeafCount, leafCount]
  | alice _ _ _ ihl ihr =>
    simp only [trueLeafCount, leafCount]
    omega
  | bob _ _ _ ihl ihr =>
    simp only [trueLeafCount, leafCount]
    omega

/-- Pull back a protocol along a preprocessing map on Alice's input. -/
def mapAlice {α α' β γ : Type*} (g : α' → α) : CommProtocol α β γ → CommProtocol α' β γ
  | .leaf out => .leaf out
  | .alice msg left right => .alice (msg ∘ g) (left.mapAlice g) (right.mapAlice g)
  | .bob msg left right => .bob msg (left.mapAlice g) (right.mapAlice g)

@[simp]
theorem eval_mapAlice {α α' β γ : Type*} (g : α' → α) (P : CommProtocol α β γ)
    (x : α') (y : β) : (P.mapAlice g).eval x y = P.eval (g x) y := by
  induction P with
  | leaf _ => rfl
  | alice msg _ _ ihl ihr =>
    simp only [mapAlice, eval, Function.comp_apply]
    split_ifs <;> simp [ihl, ihr]
  | bob msg _ _ ihl ihr =>
    simp only [mapAlice, eval]
    split_ifs <;> simp [ihl, ihr]

@[simp]
theorem depth_mapAlice {α α' β γ : Type*} (g : α' → α) (P : CommProtocol α β γ) :
    (P.mapAlice g).depth = P.depth := by
  induction P with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [mapAlice, depth, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [mapAlice, depth, ihl, ihr]

/-- Pull back a protocol along a preprocessing map on Bob's input. -/
def mapBob {α β β' γ : Type*} (g : β' → β) : CommProtocol α β γ → CommProtocol α β' γ
  | .leaf out => .leaf out
  | .alice msg left right => .alice msg (left.mapBob g) (right.mapBob g)
  | .bob msg left right => .bob (msg ∘ g) (left.mapBob g) (right.mapBob g)

@[simp]
theorem eval_mapBob {α β β' γ : Type*} (g : β' → β) (P : CommProtocol α β γ)
    (x : α) (y : β') : (P.mapBob g).eval x y = P.eval x (g y) := by
  induction P with
  | leaf _ => rfl
  | alice msg _ _ ihl ihr =>
    simp only [mapBob, eval]
    split_ifs <;> simp [ihl, ihr]
  | bob msg _ _ ihl ihr =>
    simp only [mapBob, eval, Function.comp_apply]
    split_ifs <;> simp [ihl, ihr]

@[simp]
theorem depth_mapBob {α β β' γ : Type*} (g : β' → β) (P : CommProtocol α β γ) :
    (P.mapBob g).depth = P.depth := by
  induction P with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [mapBob, depth, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [mapBob, depth, ihl, ihr]

end CommProtocol

/-- The deterministic two-party communication complexity of `f`: the minimum depth of a
deterministic protocol computing `f` (taking value `0` if no protocol computes `f`). -/
noncomputable def minCommDepth {α β γ : Type*} (f : α → β → γ) : ℕ :=
  sInf {d : ℕ | ∃ P : CommProtocol α β γ, P.Computes f ∧ P.depth = d}

theorem minCommDepth_le {α β γ : Type*} {f : α → β → γ} {P : CommProtocol α β γ}
    (hP : P.Computes f) : minCommDepth f ≤ P.depth :=
  Nat.sInf_le ⟨P, hP, rfl⟩

theorem le_minCommDepth {α β γ : Type*} {f : α → β → γ} {d : ℕ}
    (hne : ∃ P : CommProtocol α β γ, P.Computes f)
    (h : ∀ P : CommProtocol α β γ, P.Computes f → d ≤ P.depth) :
    d ≤ minCommDepth f := by
  rcases hne with ⟨P₀, hP₀⟩
  exact le_csInf ⟨P₀.depth, P₀, hP₀, rfl⟩ (by rintro _ ⟨P, hP, rfl⟩; exact h P hP)

theorem exists_protocol_minCommDepth {α β γ : Type*} {f : α → β → γ}
    (hne : ∃ P : CommProtocol α β γ, P.Computes f) :
    ∃ P : CommProtocol α β γ, P.Computes f ∧ P.depth = minCommDepth f := by
  rcases hne with ⟨P₀, hP₀⟩
  exact Nat.sInf_mem (s := {d : ℕ | ∃ P : CommProtocol α β γ, P.Computes f ∧ P.depth = d})
    ⟨P₀.depth, P₀, hP₀, rfl⟩

/-! ## Section 2: Combinatorial Rectangles, Transcripts, and Monochromatic Partitions -/

/-- A subset `R ⊆ α × β` is a combinatorial rectangle if it is a Cartesian product `A ×ˢ B`. -/
def IsRectangle {α β : Type*} (R : Set (α × β)) : Prop :=
  ∃ (A : Set α) (B : Set β), R = A ×ˢ B

/-- A subset `R ⊆ α × β` is `f`-monochromatic if `f` is constant on `R`. -/
def IsMonochromatic {α β γ : Type*} (f : α → β → γ) (R : Set (α × β)) : Prop :=
  ∃ c : γ, ∀ p ∈ R, f p.1 p.2 = c

/-- A communication transcript is the sequence of bits sent along a root-to-leaf path in a
protocol tree. -/
abbrev Transcript := List Bool

namespace CommProtocol

/-- The communication transcript generated by protocol `P` on inputs `(x, y)`. -/
def transcript {α β γ : Type*} : CommProtocol α β γ → α → β → Transcript
  | .leaf _, _, _ => []
  | .alice msg left right, x, y =>
      if msg x then true :: right.transcript x y else false :: left.transcript x y
  | .bob msg left right, x, y =>
      if msg y then true :: right.transcript x y else false :: left.transcript x y

/-- The list of all root-to-leaf transcripts in a protocol tree. -/
def leafTranscripts {α β γ : Type*} : CommProtocol α β γ → List Transcript
  | .leaf _ => [[]]
  | .alice _ left right =>
      left.leafTranscripts.map (false :: ·) ++ right.leafTranscripts.map (true :: ·)
  | .bob _ left right =>
      left.leafTranscripts.map (false :: ·) ++ right.leafTranscripts.map (true :: ·)

/-- The output label at the leaf reached by transcript `t`, or `none` if `t` is not a leaf
transcript of `P`. -/
def leafOutput {α β γ : Type*} : CommProtocol α β γ → Transcript → Option γ
  | .leaf out, [] => some out
  | .alice _ left _, false :: t => left.leafOutput t
  | .alice _ _ right, true :: t => right.leafOutput t
  | .bob _ left _, false :: t => left.leafOutput t
  | .bob _ _ right, true :: t => right.leafOutput t
  | _, _ => none

/-- Decidable indicator for Alice's side of the leaf rectangle corresponding to transcript `t`. -/
def leafRowMem {α β γ : Type*} : CommProtocol α β γ → Transcript → α → Bool
  | .leaf _, [], _ => true
  | .alice msg left _, false :: t, x => !msg x && left.leafRowMem t x
  | .alice msg _ right, true :: t, x => msg x && right.leafRowMem t x
  | .bob _ left _, false :: t, x => left.leafRowMem t x
  | .bob _ _ right, true :: t, x => right.leafRowMem t x
  | _, _, _ => false

/-- Decidable indicator for Bob's side of the leaf rectangle corresponding to transcript `t`. -/
def leafColMem {α β γ : Type*} : CommProtocol α β γ → Transcript → β → Bool
  | .leaf _, [], _ => true
  | .alice _ left _, false :: t, y => left.leafColMem t y
  | .alice _ _ right, true :: t, y => right.leafColMem t y
  | .bob msg left _, false :: t, y => !msg y && left.leafColMem t y
  | .bob msg _ right, true :: t, y => msg y && right.leafColMem t y
  | _, _, _ => false

/-- Alice's row set for the combinatorial rectangle associated with transcript `t`. -/
def leafRowSet {α β γ : Type*} (P : CommProtocol α β γ) (t : Transcript) : Set α :=
  {x | P.leafRowMem t x = true}

/-- Bob's column set for the combinatorial rectangle associated with transcript `t`. -/
def leafColSet {α β γ : Type*} (P : CommProtocol α β γ) (t : Transcript) : Set β :=
  {y | P.leafColMem t y = true}

/-- The combinatorial rectangle of input pairs following transcript `t` in protocol `P`. -/
def leafRect {α β γ : Type*} (P : CommProtocol α β γ) (t : Transcript) : Set (α × β) :=
  P.leafRowSet t ×ˢ P.leafColSet t

theorem leafTranscripts_length {α β γ : Type*} (P : CommProtocol α β γ) :
    P.leafTranscripts.length = P.leafCount := by
  induction P with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [leafTranscripts, leafCount, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [leafTranscripts, leafCount, ihl, ihr]

theorem leafTranscripts_nodup {α β γ : Type*} (P : CommProtocol α β γ) :
    P.leafTranscripts.Nodup := by
  induction P with
  | leaf _ => simp [leafTranscripts]
  | alice _ left right ihl ihr =>
    simp only [leafTranscripts, List.nodup_append]
    refine ⟨ihl.map (fun _ _ h => (List.cons.inj h).2),
      ihr.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro t₁ ht₁ t₂ ht₂ heq
    rcases List.mem_map.mp ht₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp ht₂ with ⟨_, _, rfl⟩
    exact Bool.false_ne_true (List.cons.inj heq).1
  | bob _ left right ihl ihr =>
    simp only [leafTranscripts, List.nodup_append]
    refine ⟨ihl.map (fun _ _ h => (List.cons.inj h).2),
      ihr.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro t₁ ht₁ t₂ ht₂ heq
    rcases List.mem_map.mp ht₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp ht₂ with ⟨_, _, rfl⟩
    exact Bool.false_ne_true (List.cons.inj heq).1

theorem card_leafTranscripts_toFinset {α β γ : Type*} (P : CommProtocol α β γ) :
    P.leafTranscripts.toFinset.card = P.leafCount := by
  rw [List.toFinset_card_of_nodup P.leafTranscripts_nodup, P.leafTranscripts_length]

theorem transcript_mem_leafTranscripts {α β γ : Type*} (P : CommProtocol α β γ)
    (x : α) (y : β) : P.transcript x y ∈ P.leafTranscripts := by
  induction P with
  | leaf _ => simp [transcript, leafTranscripts]
  | alice msg left right ihl ihr =>
    simp only [transcript, leafTranscripts, List.mem_append, List.mem_map]
    split_ifs with h
    · exact Or.inr ⟨right.transcript x y, ihr, rfl⟩
    · exact Or.inl ⟨left.transcript x y, ihl, rfl⟩
  | bob msg left right ihl ihr =>
    simp only [transcript, leafTranscripts, List.mem_append, List.mem_map]
    split_ifs with h
    · exact Or.inr ⟨right.transcript x y, ihr, rfl⟩
    · exact Or.inl ⟨left.transcript x y, ihl, rfl⟩

theorem leafOutput_transcript {α β γ : Type*} (P : CommProtocol α β γ) (x : α) (y : β) :
    P.leafOutput (P.transcript x y) = some (P.eval x y) := by
  induction P with
  | leaf _ => rfl
  | alice msg left right ihl ihr =>
    simp only [transcript, eval]
    split_ifs with h
    · exact ihr
    · exact ihl
  | bob msg left right ihl ihr =>
    simp only [transcript, eval]
    split_ifs with h
    · exact ihr
    · exact ihl

theorem exists_leafOutput_of_mem_leafTranscripts {α β γ : Type*} (P : CommProtocol α β γ)
    {t : Transcript} (ht : t ∈ P.leafTranscripts) : ∃ c : γ, P.leafOutput t = some c := by
  induction P generalizing t with
  | leaf out =>
    simp only [leafTranscripts, List.mem_singleton] at ht
    subst ht
    exact ⟨out, rfl⟩
  | alice _ left right ihl ihr =>
    simp only [leafTranscripts, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
    · exact ihl ht'
    · exact ihr ht'
  | bob _ left right ihl ihr =>
    simp only [leafTranscripts, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
    · exact ihl ht'
    · exact ihr ht'

theorem eval_eq_of_transcript_eq {α β γ : Type*} (P : CommProtocol α β γ)
    {x₁ x₂ : α} {y₁ y₂ : β} (h : P.transcript x₁ y₁ = P.transcript x₂ y₂) :
    P.eval x₁ y₁ = P.eval x₂ y₂ := by
  have h1 := P.leafOutput_transcript x₁ y₁
  have h2 := P.leafOutput_transcript x₂ y₂
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- Fundamental rectangle characterization: `(x, y)` lies in the leaf rectangle of transcript `t`
if and only if `P` produces transcript `t` on `(x, y)`. -/
theorem leafRowMem_and_leafColMem_iff {α β γ : Type*} (P : CommProtocol α β γ)
    (t : Transcript) (x : α) (y : β) :
    (P.leafRowMem t x && P.leafColMem t y) = true ↔ P.transcript x y = t := by
  induction P generalizing t with
  | leaf _ =>
    cases t with
    | nil => simp [leafRowMem, leafColMem, transcript]
    | cons b t' => simp [leafRowMem, leafColMem, transcript]
  | alice msg left right ihl ihr =>
    cases t with
    | nil =>
      simp only [leafRowMem, leafColMem, Bool.false_and, Bool.false_eq_true, false_iff, transcript]
      split_ifs <;> simp
    | cons b t' =>
      cases b
      · simp only [leafRowMem, leafColMem, transcript]
        cases hmsg : msg x
        · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            List.cons.injEq, true_and]
          exact ihl t'
        · simp
      · simp only [leafRowMem, leafColMem, transcript]
        cases hmsg : msg x
        · simp
        · simp only [Bool.true_and, ↓reduceIte, List.cons.injEq, true_and]
          exact ihr t'
  | bob msg left right ihl ihr =>
    cases t with
    | nil =>
      simp only [leafRowMem, leafColMem, Bool.false_and, Bool.false_eq_true, false_iff, transcript]
      split_ifs <;> simp
    | cons b t' =>
      cases b
      · simp only [leafRowMem, leafColMem, transcript]
        cases hmsg : msg y
        · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            List.cons.injEq, true_and]
          exact ihl t'
        · simp
      · simp only [leafRowMem, leafColMem, transcript]
        cases hmsg : msg y
        · simp
        · simp only [Bool.true_and, ↓reduceIte, List.cons.injEq, true_and]
          exact ihr t'

theorem mem_leafRect_iff {α β γ : Type*} (P : CommProtocol α β γ)
    (t : Transcript) (p : α × β) :
    p ∈ P.leafRect t ↔ P.transcript p.1 p.2 = t := by
  simp only [leafRect, Set.mem_prod, leafRowSet, leafColSet, Set.mem_ofPred_eq,
    ← Bool.and_eq_true, leafRowMem_and_leafColMem_iff]

theorem isRectangle_leafRect {α β γ : Type*} (P : CommProtocol α β γ) (t : Transcript) :
    IsRectangle (P.leafRect t) :=
  ⟨P.leafRowSet t, P.leafColSet t, rfl⟩

theorem leafRect_disjoint {α β γ : Type*} (P : CommProtocol α β γ)
    {t₁ t₂ : Transcript} (hne : t₁ ≠ t₂) :
    Disjoint (P.leafRect t₁) (P.leafRect t₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_leafRect_iff] at hp₁ hp₂
  exact hne (hp₁.symm.trans hp₂)

theorem isMonochromatic_leafRect {α β γ : Type*} {P : CommProtocol α β γ}
    {f : α → β → γ} (hP : P.Computes f) {t : Transcript} (ht : t ∈ P.leafTranscripts) :
    IsMonochromatic f (P.leafRect t) := by
  rcases P.exists_leafOutput_of_mem_leafTranscripts ht with ⟨c, hc⟩
  refine ⟨c, fun p hp => ?_⟩
  rw [mem_leafRect_iff] at hp
  have h1 := P.leafOutput_transcript p.1 p.2
  rw [hp, hc] at h1
  rw [← hP p.1 p.2]
  exact Option.some.inj h1.symm

end CommProtocol

/-- Every deterministic protocol `P` computing `f` partitions `α × β` into `P.leafCount` (at most
`2 ^ P.depth`) pairwise-disjoint `f`-monochromatic combinatorial rectangles indexed by the leaf
transcripts of `P`. -/
theorem protocol_monochromatic_partition {α β γ : Type*}
    {P : CommProtocol α β γ} {f : α → β → γ} (hP : P.Computes f) :
    ∃ (I : Finset Transcript) (R : Transcript → Set (α × β)),
      I.card = P.leafCount ∧
      I.card ≤ 2 ^ P.depth ∧
      (∀ t ∈ I, IsRectangle (R t)) ∧
      (∀ t ∈ I, IsMonochromatic f (R t)) ∧
      (I : Set Transcript).PairwiseDisjoint R ∧
      (⋃ t ∈ I, R t) = Set.univ := by
  refine ⟨P.leafTranscripts.toFinset, P.leafRect,
    P.card_leafTranscripts_toFinset,
    P.card_leafTranscripts_toFinset.le.trans P.leafCount_le_two_pow_depth,
    fun t _ => P.isRectangle_leafRect t,
    fun t ht => P.isMonochromatic_leafRect hP (List.mem_toFinset.mp ht),
    fun _ _ _ _ hne => P.leafRect_disjoint hne, ?_⟩
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨P.transcript p.1 p.2, List.mem_toFinset.mpr (P.transcript_mem_leafTranscripts p.1 p.2),
    (P.mem_leafRect_iff _ _).mpr rfl⟩

/-- Monochromatic rectangle cover lower bound: if every cover of `α × β` by `f`-monochromatic
combinatorial rectangles requires at least `k` rectangles, then every protocol `P` computing `f`
has `k ≤ P.leafCount ≤ 2 ^ P.depth` and `Nat.clog 2 k ≤ P.depth`. -/
theorem monochromatic_cover_lower_bound {α β γ : Type*}
    {P : CommProtocol α β γ} {f : α → β → γ} (hP : P.Computes f) {k : ℕ}
    (hk : ∀ (I : Finset (Set (α × β))),
      (∀ R ∈ I, IsRectangle R ∧ IsMonochromatic f R) →
      (⋃ R ∈ I, R) = Set.univ → k ≤ I.card) :
    k ≤ P.leafCount ∧ k ≤ 2 ^ P.depth ∧ Nat.clog 2 k ≤ P.depth := by
  classical
  let I : Finset (Set (α × β)) := P.leafTranscripts.toFinset.image P.leafRect
  have hI_prop : ∀ R ∈ I, IsRectangle R ∧ IsMonochromatic f R := by
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨t, ht, rfl⟩
    exact ⟨P.isRectangle_leafRect t, P.isMonochromatic_leafRect hP (List.mem_toFinset.mp ht)⟩
  have hI_cover : (⋃ R ∈ I, R) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨P.leafRect (P.transcript p.1 p.2), ?_, (P.mem_leafRect_iff _ _).mpr rfl⟩
    exact Finset.mem_image.mpr ⟨P.transcript p.1 p.2,
      List.mem_toFinset.mpr (P.transcript_mem_leafTranscripts p.1 p.2), rfl⟩
  have hk_le_I : k ≤ I.card := hk I hI_prop hI_cover
  have hI_le_leaf : I.card ≤ P.leafCount :=
    Finset.card_image_le.trans P.card_leafTranscripts_toFinset.le
  have hk_le_leaf : k ≤ P.leafCount := hk_le_I.trans hI_le_leaf
  have hk_le_pow : k ≤ 2 ^ P.depth := hk_le_leaf.trans P.leafCount_le_two_pow_depth
  exact ⟨hk_le_leaf, hk_le_pow, (Nat.clog_le_iff_le_pow (by decide)).mpr hk_le_pow⟩

/-! ## Section 3: The Fooling Set Method -/

/-- A finite set `S ⊆ α × β` is a fooling set for `f : α → β → γ` if all pairs in `S` evaluate to
the same constant `c`, and for any two distinct pairs `p, q ∈ S`, at least one of the cross-pairs
`(p.1, q.2)` or `(q.1, p.2)` evaluates to a value different from `c`. -/
def IsFoolingSet {α β γ : Type*} (f : α → β → γ) (S : Finset (α × β)) : Prop :=
  ∃ c : γ, (∀ p ∈ S, f p.1 p.2 = c) ∧
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → f p.1 q.2 ≠ c ∨ f q.1 p.2 ≠ c

/-- No two distinct elements of a fooling set can belong to the same `f`-monochromatic
combinatorial rectangle. -/
theorem foolingSet_eq_of_mem_mono_rect {α β γ : Type*} {f : α → β → γ}
    {S : Finset (α × β)} (hS : IsFoolingSet f S)
    {R : Set (α × β)} (hrect : IsRectangle R) (hmono : IsMonochromatic f R)
    {p q : α × β} (hpS : p ∈ S) (hqS : q ∈ S) (hpR : p ∈ R) (hqR : q ∈ R) :
    p = q := by
  by_contra hne
  rcases hS with ⟨c, hval, hcross⟩
  rcases hrect with ⟨A, B, rfl⟩
  rcases hmono with ⟨c', hc'⟩
  have hcc' : c' = c := (hc' p hpR).symm.trans (hval p hpS)
  have hpqR : (p.1, q.2) ∈ A ×ˢ B := ⟨hpR.1, hqR.2⟩
  have hqpR : (q.1, p.2) ∈ A ×ˢ B := ⟨hqR.1, hpR.2⟩
  rcases hcross p hpS q hqS hne with h1 | h2
  · exact h1 ((hc' (p.1, q.2) hpqR).trans hcc')
  · exact h2 ((hc' (q.1, p.2) hqpR).trans hcc')

/-- On a fooling set for `f`, the transcript map of any protocol computing `f` is injective. -/
theorem transcript_injOn_of_isFoolingSet {α β γ : Type*} {f : α → β → γ}
    {S : Finset (α × β)} (hS : IsFoolingSet f S)
    {P : CommProtocol α β γ} (hP : P.Computes f) :
    Set.InjOn (fun p : α × β => P.transcript p.1 p.2) (S : Set (α × β)) := by
  intro p hp q hq heq
  let t := P.transcript p.1 p.2
  have ht : t ∈ P.leafTranscripts := P.transcript_mem_leafTranscripts p.1 p.2
  exact foolingSet_eq_of_mem_mono_rect hS
    (P.isRectangle_leafRect t) (P.isMonochromatic_leafRect hP ht)
    hp hq ((P.mem_leafRect_iff t p).mpr rfl) ((P.mem_leafRect_iff t q).mpr heq.symm)

/-- Fooling set leaf-count lower bound: every protocol computing `f` has at least `S.card` leaves
for any fooling set `S`. -/
theorem foolingSet_card_le_leafCount {α β γ : Type*} {f : α → β → γ}
    {S : Finset (α × β)} (hS : IsFoolingSet f S)
    {P : CommProtocol α β γ} (hP : P.Computes f) :
    S.card ≤ P.leafCount := by
  have hsub : S.image (fun p : α × β => P.transcript p.1 p.2) ⊆ P.leafTranscripts.toFinset := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨p, _, rfl⟩
    exact List.mem_toFinset.mpr (P.transcript_mem_leafTranscripts p.1 p.2)
  have hcard : (S.image (fun p : α × β => P.transcript p.1 p.2)).card = S.card :=
    Finset.card_image_of_injOn (transcript_injOn_of_isFoolingSet hS hP)
  calc
    S.card = (S.image (fun p : α × β => P.transcript p.1 p.2)).card := hcard.symm
    _ ≤ P.leafTranscripts.toFinset.card := Finset.card_le_card hsub
    _ = P.leafCount := P.card_leafTranscripts_toFinset

/-- Fooling set exponential lower bound: `S.card ≤ 2 ^ P.depth`. -/
theorem foolingSet_card_le_two_pow_depth {α β γ : Type*} {f : α → β → γ}
    {S : Finset (α × β)} (hS : IsFoolingSet f S)
    {P : CommProtocol α β γ} (hP : P.Computes f) :
    S.card ≤ 2 ^ P.depth :=
  (foolingSet_card_le_leafCount hS hP).trans P.leafCount_le_two_pow_depth

/-- Fooling set depth lower bound: `Nat.clog 2 S.card ≤ P.depth`. -/
theorem foolingSet_depth_lower_bound {α β γ : Type*} {f : α → β → γ}
    {S : Finset (α × β)} (hS : IsFoolingSet f S)
    {P : CommProtocol α β γ} (hP : P.Computes f) :
    Nat.clog 2 S.card ≤ P.depth :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (foolingSet_card_le_two_pow_depth hS hP)

/-- Sharpened `+1` fooling set lower bound: if `S` is a fooling set with constant value `c` and
there exists an input pair `(x₀, y₀)` with `f x₀ y₀ ≠ c`, then any protocol computing `f` needs at
least `S.card + 1` leaves (one leaf per element of `S`, plus at least one leaf of a different
color). -/
theorem foolingSet_strict_lower_bound_of_exists_ne {α β γ : Type*} {f : α → β → γ}
    {S : Finset (α × β)} {c : γ}
    (hval : ∀ p ∈ S, f p.1 p.2 = c)
    (hcross : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → f p.1 q.2 ≠ c ∨ f q.1 p.2 ≠ c)
    {x₀ : α} {y₀ : β} (hne : f x₀ y₀ ≠ c)
    {P : CommProtocol α β γ} (hP : P.Computes f) :
    S.card + 1 ≤ P.leafCount ∧ S.card + 1 ≤ 2 ^ P.depth ∧ Nat.clog 2 (S.card + 1) ≤ P.depth := by
  have hS : IsFoolingSet f S := ⟨c, hval, hcross⟩
  let img := S.image (fun p : α × β => P.transcript p.1 p.2)
  let t₀ := P.transcript x₀ y₀
  have ht₀_not_mem : t₀ ∉ img := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨p, hpS, hp⟩
    have heval := P.eval_eq_of_transcript_eq hp
    rw [hP p.1 p.2, hP x₀ y₀, hval p hpS] at heval
    exact hne heval.symm
  have hsub : insert t₀ img ⊆ P.leafTranscripts.toFinset := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact List.mem_toFinset.mpr (P.transcript_mem_leafTranscripts x₀ y₀)
    · rcases Finset.mem_image.mp ht' with ⟨p, _, rfl⟩
      exact List.mem_toFinset.mpr (P.transcript_mem_leafTranscripts p.1 p.2)
  have hcard_img : img.card = S.card :=
    Finset.card_image_of_injOn (transcript_injOn_of_isFoolingSet hS hP)
  have hleaf : S.card + 1 ≤ P.leafCount := by
    calc
      S.card + 1 = img.card + 1 := by rw [hcard_img]
      _ = (insert t₀ img).card := (Finset.card_insert_of_notMem ht₀_not_mem).symm
      _ ≤ P.leafTranscripts.toFinset.card := Finset.card_le_card hsub
      _ = P.leafCount := P.card_leafTranscripts_toFinset
  have hpow : S.card + 1 ≤ 2 ^ P.depth := hleaf.trans P.leafCount_le_two_pow_depth
  exact ⟨hleaf, hpow, (Nat.clog_le_iff_le_pow (by decide)).mpr hpow⟩

/-! ## Section 4: Mehlhorn–Schmidt (1982) Log-Rank Lower Bound -/

/-- The `0`/`1` communication matrix of a Boolean two-party function `f : α → β → Bool` over a
coefficient type `K`. -/
def commMatrix (K : Type*) [Zero K] [One K] {α β : Type*} (f : α → β → Bool) : Matrix α β K :=
  Matrix.of fun x y => if f x y then 1 else 0

/-- The rank of the `0`/`1` communication matrix of `f : α → β → Bool` over `K`. -/
noncomputable def commMatrixRank (K : Type*) [CommSemiring K] {α β : Type*} [Fintype β]
    (f : α → β → Bool) : ℕ :=
  (commMatrix K f).rank

namespace CommProtocol

/-- The list of transcripts of leaves labeled `true` in a Boolean protocol tree. -/
def trueLeafTranscripts {α β : Type*} : CommProtocol α β Bool → List Transcript
  | .leaf b => if b then [[]] else []
  | .alice _ left right =>
      left.trueLeafTranscripts.map (false :: ·) ++ right.trueLeafTranscripts.map (true :: ·)
  | .bob _ left right =>
      left.trueLeafTranscripts.map (false :: ·) ++ right.trueLeafTranscripts.map (true :: ·)

theorem trueLeafTranscripts_length {α β : Type*} (P : CommProtocol α β Bool) :
    P.trueLeafTranscripts.length = P.trueLeafCount := by
  induction P with
  | leaf b => cases b <;> rfl
  | alice _ _ _ ihl ihr => simp [trueLeafTranscripts, trueLeafCount, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [trueLeafTranscripts, trueLeafCount, ihl, ihr]

theorem trueLeafTranscripts_nodup {α β : Type*} (P : CommProtocol α β Bool) :
    P.trueLeafTranscripts.Nodup := by
  induction P with
  | leaf b => cases b <;> simp [trueLeafTranscripts]
  | alice _ _ _ ihl ihr =>
    simp only [trueLeafTranscripts, List.nodup_append]
    refine ⟨ihl.map (fun _ _ h => (List.cons.inj h).2),
      ihr.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro t₁ ht₁ t₂ ht₂ heq
    rcases List.mem_map.mp ht₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp ht₂ with ⟨_, _, rfl⟩
    exact Bool.false_ne_true (List.cons.inj heq).1
  | bob _ _ _ ihl ihr =>
    simp only [trueLeafTranscripts, List.nodup_append]
    refine ⟨ihl.map (fun _ _ h => (List.cons.inj h).2),
      ihr.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro t₁ ht₁ t₂ ht₂ heq
    rcases List.mem_map.mp ht₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp ht₂ with ⟨_, _, rfl⟩
    exact Bool.false_ne_true (List.cons.inj heq).1

theorem card_trueLeafTranscripts_toFinset {α β : Type*} (P : CommProtocol α β Bool) :
    P.trueLeafTranscripts.toFinset.card = P.trueLeafCount := by
  rw [List.toFinset_card_of_nodup P.trueLeafTranscripts_nodup, P.trueLeafTranscripts_length]

theorem mem_trueLeafTranscripts_iff {α β : Type*} (P : CommProtocol α β Bool) (t : Transcript) :
    t ∈ P.trueLeafTranscripts ↔ P.leafOutput t = some true := by
  induction P generalizing t with
  | leaf b =>
    cases b <;> cases t <;> simp [trueLeafTranscripts, leafOutput]
  | alice _ left right ihl ihr =>
    cases t with
    | nil =>
      simp only [trueLeafTranscripts, List.mem_append, List.mem_map, leafOutput]
      simp
    | cons b t' =>
      cases b
      · simp only [trueLeafTranscripts, List.mem_append, List.mem_map, leafOutput]
        constructor
        · rintro (⟨s, hs, h⟩ | ⟨s, _, h⟩)
          · have hst := (List.cons.inj h).2
            subst hst
            exact (ihl s).mp hs
          · exact absurd (List.cons.inj h).1 (by decide)
        · intro h
          exact Or.inl ⟨t', (ihl t').mpr h, rfl⟩
      · simp only [trueLeafTranscripts, List.mem_append, List.mem_map, leafOutput]
        constructor
        · rintro (⟨s, _, h⟩ | ⟨s, hs, h⟩)
          · exact absurd (List.cons.inj h).1 (by decide)
          · have hst := (List.cons.inj h).2
            subst hst
            exact (ihr s).mp hs
        · intro h
          exact Or.inr ⟨t', (ihr t').mpr h, rfl⟩
  | bob _ left right ihl ihr =>
    cases t with
    | nil =>
      simp only [trueLeafTranscripts, List.mem_append, List.mem_map, leafOutput]
      simp
    | cons b t' =>
      cases b
      · simp only [trueLeafTranscripts, List.mem_append, List.mem_map, leafOutput]
        constructor
        · rintro (⟨s, hs, h⟩ | ⟨s, _, h⟩)
          · have hst := (List.cons.inj h).2
            subst hst
            exact (ihl s).mp hs
          · exact absurd (List.cons.inj h).1 (by decide)
        · intro h
          exact Or.inl ⟨t', (ihl t').mpr h, rfl⟩
      · simp only [trueLeafTranscripts, List.mem_append, List.mem_map, leafOutput]
        constructor
        · rintro (⟨s, _, h⟩ | ⟨s, hs, h⟩)
          · exact absurd (List.cons.inj h).1 (by decide)
          · have hst := (List.cons.inj h).2
            subst hst
            exact (ihr s).mp hs
        · intro h
          exact Or.inr ⟨t', (ihr t').mpr h, rfl⟩

/-- The rank-at-most-one outer-product indicator matrix of the leaf rectangle for transcript `t`. -/
def leafRectMatrix (K : Type*) [Zero K] [One K] [Mul K] {α β γ : Type*}
    (P : CommProtocol α β γ) (t : Transcript) : Matrix α β K :=
  Matrix.vecMulVec (fun x => if P.leafRowMem t x then 1 else 0)
    (fun y => if P.leafColMem t y then 1 else 0)

theorem leafRectMatrix_apply {K : Type*} [Semiring K] {α β γ : Type*}
    (P : CommProtocol α β γ) (t : Transcript) (x : α) (y : β) :
    P.leafRectMatrix K t x y = if P.transcript x y = t then 1 else 0 := by
  simp only [leafRectMatrix, Matrix.vecMulVec_apply]
  by_cases h : P.transcript x y = t
  · have hboth := (P.leafRowMem_and_leafColMem_iff t x y).mpr h
    rw [Bool.and_eq_true] at hboth
    simp [h, hboth.1, hboth.2]
  · have hnboth : ¬(P.leafRowMem t x = true ∧ P.leafColMem t y = true) := by
      intro hboth
      exact h ((P.leafRowMem_and_leafColMem_iff t x y).mp (Bool.and_eq_true _ _ |>.mpr hboth))
    rw [not_and_or] at hnboth
    rcases hnboth with hx | hy
    · simp [h, hx]
    · simp [h, hy]

end CommProtocol

/-- Matrix rank over a field is subadditive: `(A + B).rank ≤ A.rank + B.rank`. -/
theorem matrix_rank_add_le {K α β : Type*} [Field K] [Fintype β]
    (A B : Matrix α β K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hfinA : FiniteDimensional K (LinearMap.range A.mulVecLin) :=
    LinearMap.finiteDimensional_range A.mulVecLin
  have hfinB : FiniteDimensional K (LinearMap.range B.mulVecLin) :=
    LinearMap.finiteDimensional_range B.mulVecLin
  have hfinSup : FiniteDimensional K
      (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin : Submodule K (α → K)) :=
    Submodule.finiteDimensional_sup _ _
  exact (Submodule.finrank_mono hle).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Finite-sum subadditivity of matrix rank over a field. -/
theorem matrix_rank_sum_le {ι K α β : Type*} [Field K] [Fintype β]
    (s : Finset ι) (M : ι → Matrix α β K) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrix_rank_add_le (M a) (∑ i ∈ s, M i)).trans (Nat.add_le_add_left ih _)

/-- If a protocol `P` computes `f : α → β → Bool`, then `commMatrix K f` is the sum of the
outer-product matrices of all `true`-labeled leaves of `P`. -/
theorem commMatrix_eq_sum_trueLeaves (K : Type*) [Semiring K] {α β : Type*}
    {P : CommProtocol α β Bool} {f : α → β → Bool} (hP : P.Computes f) :
    commMatrix K f = ∑ t ∈ P.trueLeafTranscripts.toFinset, P.leafRectMatrix K t := by
  ext x y
  simp only [commMatrix, Matrix.of_apply, Matrix.sum_apply, CommProtocol.leafRectMatrix_apply]
  have htxy : P.leafOutput (P.transcript x y) = some (f x y) := by
    rw [← hP x y]
    exact P.leafOutput_transcript x y
  cases hf : f x y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    have hne : P.transcript x y ≠ t := by
      intro heq
      subst heq
      have ht' := (P.mem_trueLeafTranscripts_iff _).mp (List.mem_toFinset.mp ht)
      rw [htxy, hf] at ht'
      exact Bool.false_ne_true (Option.some.inj ht')
    simp [hne]
  · simp only [↓reduceIte]
    have hmem : P.transcript x y ∈ P.trueLeafTranscripts.toFinset := by
      rw [List.mem_toFinset, P.mem_trueLeafTranscripts_iff, htxy, hf]
    rw [Finset.sum_eq_single (P.transcript x y)]
    · simp
    · intro t _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact absurd hmem hnot

/-- Mehlhorn–Schmidt (1982) rank bound by `true`-leaves: every deterministic protocol `P` computing
`f : α → β → Bool` satisfies `commMatrixRank K f ≤ P.trueLeafCount`. -/
theorem commMatrix_rank_le_trueLeafCount (K : Type*) [Field K] {α β : Type*} [Fintype β]
    {P : CommProtocol α β Bool} {f : α → β → Bool} (hP : P.Computes f) :
    commMatrixRank K f ≤ P.trueLeafCount := by
  unfold commMatrixRank
  rw [commMatrix_eq_sum_trueLeaves K hP]
  calc
    (∑ t ∈ P.trueLeafTranscripts.toFinset, P.leafRectMatrix K t).rank
      ≤ ∑ t ∈ P.trueLeafTranscripts.toFinset, (P.leafRectMatrix K t).rank :=
        matrix_rank_sum_le _ _
    _ ≤ ∑ _t ∈ P.trueLeafTranscripts.toFinset, 1 := by
        apply Finset.sum_le_sum
        intro t _
        exact Matrix.rank_vecMulVec_le _ _
    _ = P.trueLeafTranscripts.toFinset.card := by simp
    _ = P.trueLeafCount := P.card_trueLeafTranscripts_toFinset

/-- Every deterministic protocol `P` computing `f : α → β → Bool` satisfies
`commMatrixRank K f ≤ P.leafCount`. -/
theorem commMatrix_rank_le_leafCount (K : Type*) [Field K] {α β : Type*} [Fintype β]
    {P : CommProtocol α β Bool} {f : α → β → Bool} (hP : P.Computes f) :
    commMatrixRank K f ≤ P.leafCount :=
  (commMatrix_rank_le_trueLeafCount K hP).trans P.trueLeafCount_le_leafCount

/-- Mehlhorn–Schmidt (1982) Log-Rank Lower Bound: for any field `K` and any deterministic protocol
`P` computing `f : α → β → Bool`, `commMatrixRank K f ≤ 2 ^ P.depth` and
`Nat.clog 2 (commMatrixRank K f) ≤ P.depth`. -/
theorem log_rank_lower_bound (K : Type*) [Field K] {α β : Type*} [Fintype β]
    {P : CommProtocol α β Bool} {f : α → β → Bool} (hP : P.Computes f) :
    commMatrixRank K f ≤ 2 ^ P.depth ∧ Nat.clog 2 (commMatrixRank K f) ≤ P.depth := by
  have hpow : commMatrixRank K f ≤ 2 ^ P.depth :=
    (commMatrix_rank_le_leafCount K hP).trans P.leafCount_le_two_pow_depth
  exact ⟨hpow, (Nat.clog_le_iff_le_pow (by decide)).mpr hpow⟩

theorem clog_commMatrixRank_le_minCommDepth (K : Type*) [Field K] {α β : Type*} [Fintype β]
    {f : α → β → Bool} (hne : ∃ P : CommProtocol α β Bool, P.Computes f) :
    Nat.clog 2 (commMatrixRank K f) ≤ minCommDepth f :=
  le_minCommDepth hne (fun _ hP => (log_rank_lower_bound K hP).2)

/-! ## Section 5: Exact Tight Bounds for Equality (`EQ_n`) and Set Disjointness (`DISJ_n`) -/

/-- The `n`-bit Equality function `EQ_n : {0, 1}^n × {0, 1}^n → Bool`. -/
def eqFunc (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (x = y)

/-- The `n`-bit Set Disjointness function `DISJ_n : {0, 1}^n × {0, 1}^n → Bool`, returning `true`
iff no coordinate `i : Fin n` satisfies `x i = true ∧ y i = true`. -/
def disjFunc (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (∀ i, !(x i && y i))

/-- The communication matrix of `eqFunc n` is the identity matrix on `Fin n → Bool`. -/
theorem commMatrix_eqFunc_eq_one (K : Type*) [Zero K] [One K] (n : ℕ) :
    commMatrix K (eqFunc n) = (1 : Matrix (Fin n → Bool) (Fin n → Bool) K) := by
  ext x y
  simp [commMatrix, eqFunc, Matrix.one_apply]

/-- Over any field (indeed any commutative semiring with strong rank condition), the communication
matrix of `EQ_n` has full rank `2 ^ n`. -/
theorem commMatrixRank_eqFunc (K : Type*) [CommSemiring K] [StrongRankCondition K] (n : ℕ) :
    commMatrixRank K (eqFunc n) = 2 ^ n := by
  unfold commMatrixRank
  rw [commMatrix_eqFunc_eq_one K n, Matrix.rank_one]
  simp

/-- Over any commutative ring with strong rank condition (in particular any field), the
communication matrix of `DISJ_n` is invertible and hence has full rank `2 ^ n`. -/
theorem commMatrixRank_disjFunc (K : Type*) [CommRing K] [StrongRankCondition K] (n : ℕ) :
    commMatrixRank K (disjFunc n) = 2 ^ n := by
  let invM : Matrix (Fin n → Bool) (Fin n → Bool) K :=
    Matrix.of fun y z =>
      ∏ i : Fin n, if y i || z i then (if y i && z i then (-1 : K) else 1) else 0
  have hmul : commMatrix K (disjFunc n) * invM = 1 := by
    ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdisj : ∀ y : Fin n → Bool,
        commMatrix K (disjFunc n) x y =
          ∏ i : Fin n, if (!(x i && y i)) = true then (1 : K) else 0 := by
      intro y
      simp only [commMatrix, Matrix.of_apply, disjFunc, decide_eq_true_eq]
      by_cases h : ∀ i : Fin n, (!(x i && y i)) = true
      · simp [h]
      · simp only [h, ↓reduceIte]
        push Not at h
        rcases h with ⟨i, hi⟩
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hi]
    have hterm : ∀ y : Fin n → Bool,
        commMatrix K (disjFunc n) x y * invM y z =
          ∏ i : Fin n,
            ((if (!(x i && y i)) = true then (1 : K) else 0) *
              (if (y i || z i) = true then
                (if (y i && z i) = true then (-1 : K) else 1) else 0)) := by
      intro y
      rw [hdisj y]
      simp only [invM, Matrix.of_apply, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (f := fun (i : Fin n) (b : Bool) =>
      (if (!(x i && b)) = true then (1 : K) else 0) *
        (if (b || z i) = true then (if (b && z i) = true then (-1 : K) else 1) else 0))]
    have hcoord : ∀ i : Fin n,
        (∑ b : Bool,
          (if (!(x i && b)) = true then (1 : K) else 0) *
            (if (b || z i) = true then (if (b && z i) = true then (-1 : K) else 1) else 0)) =
          if x i = z i then 1 else 0 := by
      intro i
      rw [Fintype.sum_bool]
      cases x i <;> cases z i <;> simp
    simp_rw [hcoord]
    by_cases hxz : x = z
    · subst hxz; simp
    · simp only [hxz, ↓reduceIte]
      have hne : ∃ i : Fin n, x i ≠ z i := Function.ne_iff.mp hxz
      rcases hne with ⟨i, hi⟩
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
  have hle : commMatrixRank K (disjFunc n) ≤ 2 ^ n := by
    unfold commMatrixRank
    exact (Matrix.rank_le_card_width _).trans_eq (by simp)
  have hge : 2 ^ n ≤ commMatrixRank K (disjFunc n) := by
    unfold commMatrixRank
    have h1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) K).rank ≤
        (commMatrix K (disjFunc n)).rank := by
      rw [← hmul]
      exact Matrix.rank_mul_le_left _ _
    rw [Matrix.rank_one] at h1
    simpa using h1
  exact le_antisymm hle hge

/-! ### Constructive Upper Bound for Any Boolean Function on `Fin n → Bool` -/

/-- Trivial depth-`(n + 1)` protocol computing any `f : (Fin n → Bool) → β → Bool`: Alice sends
all `n` bits of her input one by one, and Bob replies with the single output bit `f x y`. -/
def CommProtocol.aliceSendPrefix {β : Type*} :
    (n : ℕ) → ((Fin n → Bool) → β → Bool) → CommProtocol (Fin n → Bool) β Bool
  | 0, f => .bob (fun y => f Fin.elim0 y) (.leaf false) (.leaf true)
  | n + 1, f =>
      .alice (fun x => x 0)
        (CommProtocol.mapAlice Fin.tail
          (CommProtocol.aliceSendPrefix n (fun x' y => f (Fin.cons false x') y)))
        (CommProtocol.mapAlice Fin.tail
          (CommProtocol.aliceSendPrefix n (fun x' y => f (Fin.cons true x') y)))

theorem CommProtocol.aliceSendPrefix_computes {β : Type*} :
    ∀ (n : ℕ) (f : (Fin n → Bool) → β → Bool), (CommProtocol.aliceSendPrefix n f).Computes f
  | 0, f => by
    intro x y
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    subst hx
    simp only [aliceSendPrefix, eval]
    cases f Fin.elim0 y <;> rfl
  | n + 1, f => by
    intro x y
    simp only [aliceSendPrefix, eval, eval_mapAlice]
    cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [aliceSendPrefix_computes n (fun x' y => f (Fin.cons false x') y) (Fin.tail x) y]
      dsimp only
      have hcons : Fin.cons false (Fin.tail x) = x := by
        rw [← hx0]
        exact Fin.cons_self_tail x
      rw [hcons]
    · simp only [↓reduceIte]
      rw [aliceSendPrefix_computes n (fun x' y => f (Fin.cons true x') y) (Fin.tail x) y]
      dsimp only
      have hcons : Fin.cons true (Fin.tail x) = x := by
        rw [← hx0]
        exact Fin.cons_self_tail x
      rw [hcons]

theorem CommProtocol.aliceSendPrefix_depth {β : Type*} :
    ∀ (n : ℕ) (f : (Fin n → Bool) → β → Bool), (CommProtocol.aliceSendPrefix n f).depth = n + 1
  | 0, _ => rfl
  | n + 1, f => by
    simp only [aliceSendPrefix, depth, depth_mapAlice, aliceSendPrefix_depth, max_self]
    omega

/-- Every Boolean two-party function `f : (Fin n → Bool) → β → Bool` is computed by a
deterministic protocol of depth `n + 1`. -/
theorem exists_protocol_bool_depth_eq {β : Type*} (n : ℕ) (f : (Fin n → Bool) → β → Bool) :
    ∃ P : CommProtocol (Fin n → Bool) β Bool, P.Computes f ∧ P.depth = n + 1 :=
  ⟨CommProtocol.aliceSendPrefix n f,
    CommProtocol.aliceSendPrefix_computes n f,
    CommProtocol.aliceSendPrefix_depth n f⟩

/-! ### Exact Tight Bounds for Equality (`EQ_n`) -/

/-- The canonical diagonal fooling set `{(x, x) | x : Fin n → Bool}` of size `2 ^ n` for `EQ_n`. -/
def eqFoolingSet (n : ℕ) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  Finset.univ.image (fun x => (x, x))

theorem eqFoolingSet_card (n : ℕ) : (eqFoolingSet n).card = 2 ^ n := by
  unfold eqFoolingSet
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  simp

theorem eqFoolingSet_val (n : ℕ) :
    ∀ p ∈ eqFoolingSet n, eqFunc n p.1 p.2 = true := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
  simp [eqFunc]

theorem eqFoolingSet_cross (n : ℕ) :
    ∀ p ∈ eqFoolingSet n, ∀ q ∈ eqFoolingSet n, p ≠ q →
      eqFunc n p.1 q.2 ≠ true ∨ eqFunc n q.1 p.2 ≠ true := by
  intro p hp q hq hne
  rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨y, _, rfl⟩
  have hxy : x ≠ y := fun h => hne (by subst h; rfl)
  exact Or.inl (by simp [eqFunc, hxy])

theorem isFoolingSet_eqFoolingSet (n : ℕ) : IsFoolingSet (eqFunc n) (eqFoolingSet n) :=
  ⟨true, eqFoolingSet_val n, eqFoolingSet_cross n⟩

/-- Every deterministic protocol computing `EQ_n` has depth at least `n`. -/
theorem eq_comm_depth_lower_bound {n : ℕ}
    {P : CommProtocol (Fin n → Bool) (Fin n → Bool) Bool} (hP : P.Computes (eqFunc n)) :
    n ≤ P.depth := by
  have h := foolingSet_depth_lower_bound (isFoolingSet_eqFoolingSet n) hP
  rw [eqFoolingSet_card n, Nat.clog_pow _ _ (by decide)] at h
  exact h

/-- For `n ≥ 1`, every deterministic protocol computing `EQ_n` has depth at least `n + 1`. -/
theorem eq_comm_depth_lower_bound_pos {n : ℕ} (hn : 1 ≤ n)
    {P : CommProtocol (Fin n → Bool) (Fin n → Bool) Bool} (hP : P.Computes (eqFunc n)) :
    n + 1 ≤ P.depth := by
  let x₀ : Fin n → Bool := fun _ => false
  let y₀ : Fin n → Bool := fun _ => true
  have hne : eqFunc n x₀ y₀ ≠ true := by
    intro heq
    rw [eqFunc, decide_eq_true_eq] at heq
    have h0 := congrFun heq ⟨0, by omega⟩
    exact Bool.false_ne_true h0
  have hpow := (foolingSet_strict_lower_bound_of_exists_ne
    (eqFoolingSet_val n) (eqFoolingSet_cross n) hne hP).2.1
  rw [eqFoolingSet_card n] at hpow
  by_contra hlt
  push Not at hlt
  have hle : 2 ^ P.depth ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp hlt)
  omega

/-- Constructive upper bound for `EQ_n`: there exists a deterministic protocol of depth at most
`n + 1` computing `EQ_n`. -/
theorem eq_comm_depth_upper_bound (n : ℕ) :
    ∃ P : CommProtocol (Fin n → Bool) (Fin n → Bool) Bool,
      P.Computes (eqFunc n) ∧ P.depth ≤ n + 1 := by
  rcases exists_protocol_bool_depth_eq n (eqFunc n) with ⟨P, hP, hd⟩
  exact ⟨P, hP, hd.le⟩

theorem minCommDepth_eqFunc_zero : minCommDepth (eqFunc 0) = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hP : (CommProtocol.leaf true : CommProtocol (Fin 0 → Bool) (Fin 0 → Bool) Bool).Computes
      (eqFunc 0) := by
    intro x y
    have hxy : x = y := Subsingleton.elim x y
    simp [CommProtocol.eval, eqFunc, hxy]
  exact minCommDepth_le hP

/-- Exact deterministic communication complexity of `EQ_n` for `n ≥ 1`:
`minCommDepth (eqFunc n) = n + 1`. -/
theorem minCommDepth_eqFunc {n : ℕ} (hn : 1 ≤ n) :
    minCommDepth (eqFunc n) = n + 1 := by
  apply le_antisymm
  · rcases eq_comm_depth_upper_bound n with ⟨P, hP, hd⟩
    exact (minCommDepth_le hP).trans hd
  · rcases eq_comm_depth_upper_bound n with ⟨P₀, hP₀, _⟩
    exact le_minCommDepth ⟨P₀, hP₀⟩ (fun _ hP => eq_comm_depth_lower_bound_pos hn hP)

/-! ### Exact Tight Bounds for Set Disjointness (`DISJ_n`) -/

/-- The canonical complement fooling set `{(x, !x) | x : Fin n → Bool}` of size `2 ^ n` for
`DISJ_n`. -/
def disjFoolingSet (n : ℕ) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  Finset.univ.image (fun x => (x, fun i => !x i))

theorem disjFoolingSet_card (n : ℕ) : (disjFoolingSet n).card = 2 ^ n := by
  unfold disjFoolingSet
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  simp

theorem disjFoolingSet_val (n : ℕ) :
    ∀ p ∈ disjFoolingSet n, disjFunc n p.1 p.2 = true := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
  simp only [disjFunc, decide_eq_true_eq]
  intro i
  cases x i <;> rfl

theorem disjFoolingSet_cross (n : ℕ) :
    ∀ p ∈ disjFoolingSet n, ∀ q ∈ disjFoolingSet n, p ≠ q →
      disjFunc n p.1 q.2 ≠ true ∨ disjFunc n q.1 p.2 ≠ true := by
  intro p hp q hq hne
  rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨y, _, rfl⟩
  have hxy : x ≠ y := fun h => hne (by subst h; rfl)
  rcases Function.ne_iff.mp hxy with ⟨i, hi⟩
  cases hx : x i <;> cases hy : y i
  · exact absurd (hx.trans hy.symm) hi
  · right
    intro htrue
    rw [disjFunc, decide_eq_true_eq] at htrue
    have hi' := htrue i
    simp [hx, hy] at hi'
  · left
    intro htrue
    rw [disjFunc, decide_eq_true_eq] at htrue
    have hi' := htrue i
    simp [hx, hy] at hi'
  · exact absurd (hx.trans hy.symm) hi

theorem isFoolingSet_disjFoolingSet (n : ℕ) : IsFoolingSet (disjFunc n) (disjFoolingSet n) :=
  ⟨true, disjFoolingSet_val n, disjFoolingSet_cross n⟩

/-- Every deterministic protocol computing `DISJ_n` has depth at least `n`. -/
theorem disj_comm_depth_lower_bound {n : ℕ}
    {P : CommProtocol (Fin n → Bool) (Fin n → Bool) Bool} (hP : P.Computes (disjFunc n)) :
    n ≤ P.depth := by
  have h := foolingSet_depth_lower_bound (isFoolingSet_disjFoolingSet n) hP
  rw [disjFoolingSet_card n, Nat.clog_pow _ _ (by decide)] at h
  exact h

/-- For `n ≥ 1`, every deterministic protocol computing `DISJ_n` has depth at least `n + 1`. -/
theorem disj_comm_depth_lower_bound_pos {n : ℕ} (hn : 1 ≤ n)
    {P : CommProtocol (Fin n → Bool) (Fin n → Bool) Bool} (hP : P.Computes (disjFunc n)) :
    n + 1 ≤ P.depth := by
  let x₀ : Fin n → Bool := fun _ => true
  have hne : disjFunc n x₀ x₀ ≠ true := by
    intro htrue
    rw [disjFunc, decide_eq_true_eq] at htrue
    have h0 := htrue ⟨0, by omega⟩
    simp [x₀] at h0
  have hpow := (foolingSet_strict_lower_bound_of_exists_ne
    (disjFoolingSet_val n) (disjFoolingSet_cross n) hne hP).2.1
  rw [disjFoolingSet_card n] at hpow
  by_contra hlt
  push Not at hlt
  have hle : 2 ^ P.depth ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp hlt)
  omega

/-- Constructive upper bound for `DISJ_n`: there exists a deterministic protocol of depth at most
`n + 1` computing `DISJ_n`. -/
theorem disj_comm_depth_upper_bound (n : ℕ) :
    ∃ P : CommProtocol (Fin n → Bool) (Fin n → Bool) Bool,
      P.Computes (disjFunc n) ∧ P.depth ≤ n + 1 := by
  rcases exists_protocol_bool_depth_eq n (disjFunc n) with ⟨P, hP, hd⟩
  exact ⟨P, hP, hd.le⟩

theorem minCommDepth_disjFunc_zero : minCommDepth (disjFunc 0) = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hP : (CommProtocol.leaf true : CommProtocol (Fin 0 → Bool) (Fin 0 → Bool) Bool).Computes
      (disjFunc 0) := by
    intro x y
    symm
    simp only [CommProtocol.eval, disjFunc, decide_eq_true_eq]
    intro i
    exact Fin.elim0 i
  exact minCommDepth_le hP

/-- Exact deterministic communication complexity of `DISJ_n` for `n ≥ 1`:
`minCommDepth (disjFunc n) = n + 1`. -/
theorem minCommDepth_disjFunc {n : ℕ} (hn : 1 ≤ n) :
    minCommDepth (disjFunc n) = n + 1 := by
  apply le_antisymm
  · rcases disj_comm_depth_upper_bound n with ⟨P, hP, hd⟩
    exact (minCommDepth_le hP).trans hd
  · rcases disj_comm_depth_upper_bound n with ⟨P₀, hP₀, _⟩
    exact le_minCommDepth ⟨P₀, hP₀⟩ (fun _ hP => disj_comm_depth_lower_bound_pos hn hP)

end ComplexityTheory
