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

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Defs

/-!
# Žák's Complement-Free Delayed Diagonalization and Abstract NTIME Hierarchy

This file formalizes Stanislav Žák's (1983) delayed diagonalization method for separating
nondeterministic time complexity classes without assuming closure under complementation:

1. `zak_interval_disagreement`: The one-block argument in Žák's Theorem 2.1 (pp. 330–331),
   showing that if a language `D` positively mimics a machine `M` shifted by `+1` on `[a, b)`
   and complements `M` only once at the stretched endpoint `b` (against `a`), matching Žák's
   construction with `a = |r|` and `b = |r| + z(r)`, then `D` and `M` must disagree at some
   point in `[a, b]`.
2. `IntervalPartition`: Constructive partition of `ℕ` into disjoint contiguous blocks
   `[lo i, hi i]` together with a computable `blockOf` map and uniqueness lemmas.
3. `abstract_zak_ntime_hierarchy`: Abstract separation by a witness language
   (`∃ L, L ∈ NClass S g ∧ L ∉ NClass S f`), assuming upper-class membership
   `zakDiagLang S P f ∈ NClass S g`. Here nonmembership is exact (one block per machine index),
   whereas Žák repeats each target on arbitrarily late blocks to rule out agreement up to
   finitely many inputs (Theorem 2.1) and constructs the upper-class machine (Theorem 2.2).
4. `abstract_zak_ntime_hierarchy_bigO`: Big-`O` separation by a witness language
   (`∃ L, L ∈ NClassBigO S g ∧ L ∉ NClassBigO S f`), assuming upper-class membership and
   indexing machine/constant pairs via `Nat.unpair`.
5. `clockedSystem_strict_separation`: A concrete non-vacuous instantiation on a bounded
   acceptance system producing a witness language in
   `NClass (clockedSystem P f) g \ NClass (clockedSystem P f) f`.

Note that the abstract theorems establish separation by a witness language (and hence
`NClass S f ≠ NClass S g`); deducing strict containment `NClass S f ⊂ NClass S g` requires an
additional class-inclusion hypothesis `NClass S f ⊆ NClass S g`, because `Acc_mono` preserves
acceptance under larger budgets but `NClass` requires pointwise equality of rejections as well.

*References:*
- Stanislav Žák. *A Turing machine time hierarchy*. Theoretical Computer Science,
  26(3):327–333, 1983 (especially Theorems 2.1–2.2, pp. 330–331).
- Sanjeev Arora and Boaz Barak. *Computational Complexity: A Modern Approach*.
  Cambridge University Press, 2009, Theorem 3.2.
-/

@[expose] public section

namespace ComplexityTheory

section ZakCore

/-- **One-Block Argument in Žák's Theorem 2.1 (1983, pp. 330–331):**
If `D` positively mimics `M` shifted by `+1` across `[a, b)` (`D n = M (n + 1)`) and flips
`M` only once at the far endpoint `b` (`D b = !(M a)`), then `D` and `M` must disagree at
some point `n ∈ [a, b]`. Crucially, `M` is never negated on the interior `[a, b)`.
This matches the shift and endpoint complement in Žák's Theorem 2.1 with `a = |r|` and
`b = |r| + z(r)` (where Žák additionally repeats each target on arbitrarily late blocks to
rule out agreement up to finitely many inputs). -/
theorem zak_interval_disagreement {a b : ℕ} (hab : a ≤ b) (D M : ℕ → Bool)
    (h_shift : ∀ n, a ≤ n → n < b → D n = M (n + 1))
    (h_flip : D b = !(M a)) :
    ∃ n, a ≤ n ∧ n ≤ b ∧ D n ≠ M n := by
  by_contra h_all
  have h_eq : ∀ n, a ≤ n → n ≤ b → D n = M n := by
    intro n ha hb
    by_contra hne
    exact h_all ⟨n, ha, hb, hne⟩
  have h_const : ∀ k, k ≤ b - a → M (a + k) = M a := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hlt : a + k < b := by omega
      have h1 : D (a + k) = M (a + k + 1) := h_shift (a + k) (by omega) hlt
      have h2 : D (a + k) = M (a + k) := h_eq (a + k) (by omega) (by omega)
      have h3 : M (a + k) = M a := ih (by omega)
      calc M (a + (k + 1))
          = M (a + k + 1) := rfl
        _ = D (a + k) := h1.symm
        _ = M (a + k) := h2
        _ = M a := h3
  have hMb : M b = M a := by
    have h := h_const (b - a) (le_refl _)
    have hadd : a + (b - a) = b := by omega
    rwa [hadd] at h
  have hDb : D b = M b := h_eq b hab (le_refl b)
  rw [h_flip, hMb] at hDb
  cases hma : M a <;> simp [hma] at hDb

/-- A partition of `ℕ` into disjoint contiguous blocks `[lo i, hi i]`
starting at `lo 0 = 0` with `lo (i + 1) = hi i + 1`. -/
structure IntervalPartition where
  /-- Left endpoint of block `i`. -/
  lo : ℕ → ℕ
  /-- Right endpoint of block `i`. -/
  hi : ℕ → ℕ
  /-- Block `0` starts at `0`. -/
  lo_zero : lo 0 = 0
  /-- Every block is nonempty (`lo i ≤ hi i`). -/
  lo_le_hi : ∀ i, lo i ≤ hi i
  /-- Consecutive blocks are adjacent (`lo (i + 1) = hi i + 1`). -/
  lo_succ : ∀ i, lo (i + 1) = hi i + 1

namespace IntervalPartition

/-- `lo` is strictly increasing: `i ≤ lo i`. -/
lemma index_le_lo (P : IntervalPartition) : ∀ i, i ≤ P.lo i
  | 0 => by rw [P.lo_zero]
  | i + 1 => by
    have ih := P.index_le_lo i
    have hle := P.lo_le_hi i
    have hsucc := P.lo_succ i
    omega

/-- `lo` is strictly monotone. -/
lemma lo_strictMono (P : IntervalPartition) {i j : ℕ} (hij : i < j) : P.lo i < P.lo j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep : P.lo j < P.lo (j + 1) := by
      have hle := P.lo_le_hi j
      have hsucc := P.lo_succ j
      omega
    by_cases h : i = j
    · subst h; exact hstep
    · exact lt_trans (ih (by omega)) hstep

/-- `lo` is monotone. -/
lemma lo_mono (P : IntervalPartition) {i j : ℕ} (hij : i ≤ j) : P.lo i ≤ P.lo j := by
  by_cases h : i = j
  · subst h; exact le_refl _
  · exact Nat.le_of_lt (P.lo_strictMono (by omega))

/-- Disjointness of blocks: if `i < j`, then `hi i < lo j`. -/
lemma hi_lt_lo (P : IntervalPartition) {i j : ℕ} (hij : i < j) : P.hi i < P.lo j := by
  have hsucc : P.lo (i + 1) = P.hi i + 1 := P.lo_succ i
  have hmono : P.lo (i + 1) ≤ P.lo j := P.lo_mono (by omega)
  omega

/-- Helper scanning downward from `k` to find the block containing `n`. -/
def blockOfAux (P : IntervalPartition) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if P.lo (k + 1) ≤ n then k + 1 else P.blockOfAux n k

private lemma blockOfAux_spec (P : IntervalPartition) (n : ℕ) :
    ∀ k, n < P.lo (k + 1) →
      P.lo (P.blockOfAux n k) ≤ n ∧ n ≤ P.hi (P.blockOfAux n k)
  | 0, hlt => by
    have h0 := P.lo_zero
    have h1 := P.lo_succ 0
    simp only [blockOfAux]
    omega
  | k + 1, hlt => by
    simp only [blockOfAux]
    split
    · rename_i hle
      have hsucc := P.lo_succ (k + 1)
      exact ⟨hle, by omega⟩
    · rename_i hnot
      exact P.blockOfAux_spec n k (by omega)

/-- The unique block index `i` such that `n ∈ [P.lo i, P.hi i]`. -/
def blockOf (P : IntervalPartition) (n : ℕ) : ℕ :=
  P.blockOfAux n n

lemma lo_blockOf_le (P : IntervalPartition) (n : ℕ) : P.lo (P.blockOf n) ≤ n := by
  have hlt : n < P.lo (n + 1) := by
    have h := P.index_le_lo (n + 1)
    omega
  exact (P.blockOfAux_spec n n hlt).1

lemma le_hi_blockOf (P : IntervalPartition) (n : ℕ) : n ≤ P.hi (P.blockOf n) := by
  have hlt : n < P.lo (n + 1) := by
    have h := P.index_le_lo (n + 1)
    omega
  exact (P.blockOfAux_spec n n hlt).2

/-- Uniqueness of the block containing `n`. -/
theorem blockOf_eq_of_mem (P : IntervalPartition) {i n : ℕ}
    (hlo : P.lo i ≤ n) (hhi : n ≤ P.hi i) : P.blockOf n = i := by
  have hlo' := P.lo_blockOf_le n
  have hhi' := P.le_hi_blockOf n
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := P.hi_lt_lo hlt
    omega
  · have := P.hi_lt_lo hgt
    omega

/-- Construct an `IntervalPartition` from any block-length function `step : ℕ → ℕ`
(so block `i` has length `step i + 1`, i.e., `hi i = lo i + step i`). -/
def ofStep (step : ℕ → ℕ) : IntervalPartition where
  lo := fun i => Nat.rec 0 (fun k acc => acc + step k + 1) i
  hi := fun i => Nat.rec 0 (fun k acc => acc + step k + 1) i + step i
  lo_zero := rfl
  lo_le_hi := fun i => by omega
  lo_succ := fun i => rfl

end IntervalPartition

end ZakCore

section AbstractHierarchy

/-- An abstract (not necessarily complement-closed) time-bounded acceptance system on unary
inputs `1^n` (`n : ℕ`). `Acc i t n = true` means machine `i` accepts `1^n` within budget `t`. -/
structure AbstractNondetSystem where
  /-- Acceptance predicate `Acc i budget n`. -/
  Acc : ℕ → ℕ → ℕ → Bool
  /-- Acceptance is monotone in the time budget. -/
  Acc_mono : ∀ i n {t₁ t₂}, t₁ ≤ t₂ → Acc i t₁ n = true → Acc i t₂ n = true
  /-- Every machine occurs at arbitrarily large indices (for absorbing finite index shifts). -/
  inf_copies : ∀ i N, ∃ j, N ≤ j ∧ ∀ t n, Acc j t n = Acc i t n

/-- Unary languages accepted in `S` within exact time budget `f`. -/
def NClass (S : AbstractNondetSystem) (f : ℕ → ℕ) : Set (ℕ → Bool) :=
  { L | ∃ i, ∀ n, L n = S.Acc i (f n) n }

/-- Unary languages accepted in `S` within big-`O` time budget `c * f n + c`. -/
def NClassBigO (S : AbstractNondetSystem) (f : ℕ → ℕ) : Set (ℕ → Bool) :=
  { L | ∃ i c, ∀ n, L n = S.Acc i (c * f n + c) n }

/-- Žák's lazy diagonal language on an `IntervalPartition P` for exact bound `f`:
on the interior `[lo i, hi i)` of block `i`, positively simulate machine `i` on `n + 1`;
at the stretched endpoint `hi i`, flip machine `i` on `lo i`. -/
def zakDiagLang (S : AbstractNondetSystem) (P : IntervalPartition) (f : ℕ → ℕ) (n : ℕ) : Bool :=
  let i := P.blockOf n
  if n < P.hi i then S.Acc i (f (n + 1)) (n + 1)
  else !(S.Acc i (f (P.lo i)) (P.lo i))

/-- **Exact Nonmembership of Žák's Lazy Diagonal Language (Exact Budget):**
`zakDiagLang S P f` does not belong to `NClass S f`, unconditionally (via the one-block
disagreement lemma `zak_interval_disagreement` applied to block `i` for each machine `i`).
Unlike Žák's Theorem 2.1, which repeats each machine on arbitrarily late blocks to rule out
agreement up to finitely many inputs, this lemma states exact nonmembership. -/
theorem zakDiagLang_not_mem_NClass (S : AbstractNondetSystem) (P : IntervalPartition) (f : ℕ → ℕ) :
    zakDiagLang S P f ∉ NClass S f := by
  rintro ⟨i, hi⟩
  have hshift : ∀ n, P.lo i ≤ n → n < P.hi i →
      zakDiagLang S P f n = S.Acc i (f (n + 1)) (n + 1) := by
    intro n hlo hlt
    have hblk : P.blockOf n = i := P.blockOf_eq_of_mem hlo (Nat.le_of_lt hlt)
    simp only [zakDiagLang, hblk, hlt, ↓reduceIte]
  have hflip : zakDiagLang S P f (P.hi i) = !(S.Acc i (f (P.lo i)) (P.lo i)) := by
    have hblk : P.blockOf (P.hi i) = i := P.blockOf_eq_of_mem (P.lo_le_hi i) (le_refl _)
    simp only [zakDiagLang, hblk, lt_irrefl, ↓reduceIte]
  obtain ⟨n, _, _, hne⟩ :=
    zak_interval_disagreement (P.lo_le_hi i) (zakDiagLang S P f) (fun m => S.Acc i (f m) m)
      hshift hflip
  exact hne (hi n)

/-- **Abstract Žák Separation by a Witness Language (Exact Budget):**
Assuming upper-class membership `h_upper : zakDiagLang S P f ∈ NClass S g` (which in Žák's
Theorem 2.2 is supplied by constructing the upper-class simulating machine), there exists a
witness language `L ∈ NClass S g` with `L ∉ NClass S f`.
Deducing strict containment `NClass S f ⊂ NClass S g` requires an additional class-inclusion
hypothesis `NClass S f ⊆ NClass S g`: `Acc_mono` preserves acceptance when the budget increases,
but `NClass` requires equality of the entire language, including its rejections. -/
theorem abstract_zak_ntime_hierarchy (S : AbstractNondetSystem) (P : IntervalPartition)
    (f g : ℕ → ℕ)
    (h_upper : zakDiagLang S P f ∈ NClass S g) :
    ∃ L : ℕ → Bool, L ∈ NClass S g ∧ L ∉ NClass S f :=
  ⟨zakDiagLang S P f, h_upper, zakDiagLang_not_mem_NClass S P f⟩

/-- Žák's lazy diagonal language for big-`O` budgets `c * f n + c`, indexing `(i, c)` across
blocks via `Nat.unpair`. -/
def zakDiagLangBigO (S : AbstractNondetSystem) (P : IntervalPartition) (f : ℕ → ℕ) (n : ℕ) : Bool :=
  let k := P.blockOf n
  let i := (Nat.unpair k).1
  let c := (Nat.unpair k).2
  if n < P.hi k then S.Acc i (c * f (n + 1) + c) (n + 1)
  else !(S.Acc i (c * f (P.lo k) + c) (P.lo k))

/-- **Exact Nonmembership of Žák's Lazy Diagonal Language (Big-`O` Budget):**
`zakDiagLangBigO S P f` lies outside `NClassBigO S f` unconditionally, via the one-block
disagreement lemma `zak_interval_disagreement` applied to block `Nat.pair i c`. -/
theorem zakDiagLangBigO_not_mem_NClassBigO (S : AbstractNondetSystem) (P : IntervalPartition)
    (f : ℕ → ℕ) :
    zakDiagLangBigO S P f ∉ NClassBigO S f := by
  rintro ⟨i, c, hic⟩
  let k := Nat.pair i c
  have h1 : (Nat.unpair k).1 = i := by simp [k]
  have h2 : (Nat.unpair k).2 = c := by simp [k]
  have hshift : ∀ n, P.lo k ≤ n → n < P.hi k →
      zakDiagLangBigO S P f n = S.Acc i (c * f (n + 1) + c) (n + 1) := by
    intro n hlo hlt
    have hblk : P.blockOf n = k := P.blockOf_eq_of_mem hlo (Nat.le_of_lt hlt)
    simp only [zakDiagLangBigO, hblk, h1, h2, hlt, ↓reduceIte]
  have hflip : zakDiagLangBigO S P f (P.hi k) = !(S.Acc i (c * f (P.lo k) + c) (P.lo k)) := by
    have hblk : P.blockOf (P.hi k) = k := P.blockOf_eq_of_mem (P.lo_le_hi k) (le_refl _)
    simp only [zakDiagLangBigO, hblk, h1, h2, lt_irrefl, ↓reduceIte]
  obtain ⟨n, _, _, hne⟩ :=
    zak_interval_disagreement (P.lo_le_hi k) (zakDiagLangBigO S P f)
      (fun m => S.Acc i (c * f m + c) m) hshift hflip
  exact hne (hic n)

/-- **Abstract Žák Big-`O` Separation by a Witness Language:**
Assuming upper-class membership `h_upper : zakDiagLangBigO S P f ∈ NClassBigO S g`, there
exists a witness language `L ∈ NClassBigO S g` with `L ∉ NClassBigO S f`. Deducing strict
containment `NClassBigO S f ⊂ NClassBigO S g` requires a separate inclusion hypothesis
`NClassBigO S f ⊆ NClassBigO S g`. -/
theorem abstract_zak_ntime_hierarchy_bigO (S : AbstractNondetSystem) (P : IntervalPartition)
    (f g : ℕ → ℕ)
    (h_upper : zakDiagLangBigO S P f ∈ NClassBigO S g) :
    ∃ L : ℕ → Bool, L ∈ NClassBigO S g ∧ L ∉ NClassBigO S f :=
  ⟨zakDiagLangBigO S P f, h_upper, zakDiagLangBigO_not_mem_NClassBigO S P f⟩

/-- Assuming `zakDiagLang S P f ∈ NClass S g`, the classes `NClass S f` and `NClass S g` are
distinct (`NClass S f ≠ NClass S g`), separated by the witness language `zakDiagLang S P f`. -/
theorem NClass_ne_of_zak_upper (S : AbstractNondetSystem) (P : IntervalPartition)
    (f g : ℕ → ℕ) (h_upper : zakDiagLang S P f ∈ NClass S g) :
    NClass S f ≠ NClass S g := by
  intro hEq
  have hmem : zakDiagLang S P f ∈ NClass S f := hEq ▸ h_upper
  exact zakDiagLang_not_mem_NClass S P f hmem

end AbstractHierarchy

section ConcreteInstantiation

/-- A concrete budget-recursive acceptance function:
- Machine tag `k = 0` (the diagonalizer) runs Žák's lazy diagonalization when given budget
  strictly exceeding the simulated budget (`f (n + 1) < t` on interiors, `f (P.lo b) < t`
  at endpoints), terminating cleanly by well-founded recursion on `t`.
- Machine tag `k + 1` accepts `(t, n)` iff `k < t ∧ n < t`.
All behaviors repeat infinitely often via `k := (Nat.unpair i).1`. -/
def clockedAcc (P : IntervalPartition) (f : ℕ → ℕ) (i t n : ℕ) : Bool :=
  match (Nat.unpair i).1 with
  | 0 =>
    let b := P.blockOf n
    if n < P.hi b then
      if f (n + 1) < t then clockedAcc P f b (f (n + 1)) (n + 1) else false
    else
      if f (P.lo b) < t then !(clockedAcc P f b (f (P.lo b)) (P.lo b)) else false
  | k + 1 => decide (k < t ∧ n < t)
termination_by t

lemma clockedAcc_mono (P : IntervalPartition) (f : ℕ → ℕ) (i n : ℕ) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (hacc : clockedAcc P f i t₁ n = true) :
    clockedAcc P f i t₂ n = true := by
  unfold clockedAcc at hacc ⊢
  cases h : (Nat.unpair i).1 with
  | zero =>
    simp only [h] at hacc ⊢
    by_cases hlt : n < P.hi (P.blockOf n)
    · simp only [hlt, ↓reduceIte] at hacc ⊢
      split at hacc
      · rename_i h1
        have h2 : f (n + 1) < t₂ := lt_of_lt_of_le h1 hle
        simp only [h2, ↓reduceIte]
        exact hacc
      · cases hacc
    · simp only [hlt, ↓reduceIte] at hacc ⊢
      split at hacc
      · rename_i h1
        have h2 : f (P.lo (P.blockOf n)) < t₂ := lt_of_lt_of_le h1 hle
        simp only [h2, ↓reduceIte]
        exact hacc
      · cases hacc
  | succ k =>
    simp only [h, decide_eq_true_eq] at hacc ⊢
    omega

/-- Concrete `AbstractNondetSystem` backed by `clockedAcc`. -/
def clockedSystem (P : IntervalPartition) (f : ℕ → ℕ) : AbstractNondetSystem where
  Acc := clockedAcc P f
  Acc_mono := clockedAcc_mono P f
  inf_copies := fun i N =>
    ⟨Nat.pair (Nat.unpair i).1 N, Nat.right_le_pair _ _, fun t n => by
      unfold clockedAcc
      simp only [Nat.unpair_pair]⟩

/-- **Concrete Non-Vacuity Theorem (Witness-Language Separation):**
Whenever `g` strictly dominates `f (n + 1)` everywhere and `f (P.lo b)` at every endpoint
`P.hi b`, `zakDiagLang` witnesses that `NClass (clockedSystem P f) g` contains a language
outside `NClass (clockedSystem P f) f`. (Class inclusion `NClass ... f ⊆ NClass ... g` is not
claimed and fails in general—for instance, on singleton blocks with `f n = 0` and `g n = n + 1`.) -/
theorem clockedSystem_strict_separation (P : IntervalPartition) (f g : ℕ → ℕ)
    (h_int : ∀ n, f (n + 1) < g n)
    (h_end : ∀ b, f (P.lo b) < g (P.hi b)) :
    ∃ L : ℕ → Bool,
      L ∈ NClass (clockedSystem P f) g ∧ L ∉ NClass (clockedSystem P f) f := by
  refine abstract_zak_ntime_hierarchy (clockedSystem P f) P f g ⟨Nat.pair 0 0, fun n => ?_⟩
  change zakDiagLang (clockedSystem P f) P f n = clockedAcc P f (Nat.pair 0 0) (g n) n
  conv_rhs => unfold clockedAcc
  simp only [Nat.unpair_pair, zakDiagLang, clockedSystem]
  by_cases hlt : n < P.hi (P.blockOf n)
  · simp only [hlt, ↓reduceIte, h_int n]
  · have hEq : n = P.hi (P.blockOf n) := by
      have hle := P.le_hi_blockOf n
      omega
    have hend : f (P.lo (P.blockOf n)) < g n := by
      have h := h_end (P.blockOf n)
      rwa [← hEq] at h
    simp only [hlt, ↓reduceIte, hend]

end ConcreteInstantiation

end ComplexityTheory
