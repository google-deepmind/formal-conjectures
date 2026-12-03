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

public import FormalConjecturesForMathlib.Computability.BPPSubsetInPPoly
public import FormalConjecturesForMathlib.Computability.Circuit
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Goldreich–Levin Hardcore Predicate & Fourier List-Decoding

A completely discrete, division-free formalization of the Goldreich–Levin theorem
(Goldreich–Levin, STOC 1989) using exact integer Walsh–Hadamard analysis, Rackoff's
pairwise-independent subspace recovery, and explicit straight-line `CircuitGate` inverter
compilation reusing `parallelCircuits` and `buildThreshold` from `BPPSubsetInPPoly.lean`.

## Main results

* `ComplexityTheory.parseval_fourierSum`: Exact integer Parseval identity on `{0, 1}ⁿ`:
  `∑ x, (fourierSum P x)² = (2ⁿ)²`.
* `ComplexityTheory.goldreichLevin_heavy_card_le`: Kushilevitz–Mansour / Goldreich–Levin
  heavy Fourier list-size bound: at most `(b / a)²` strings `x` have `|fourierSum P x| ≥ (a/b) 2ⁿ`.
* `ComplexityTheory.goldreichLevin_list_decode`: Rackoff pairwise-independent subspace recovery:
  if `P` predicts `⟨x, r⟩` with advantage `≥ a / b` and `n * b² ≤ 2 * (2ˡ - 1) * a²`, then for at
  least `1/2` of all matrices `V : Fin l → Fin n → Bool`, the `2ˡ`-element candidate list
  `{glRecoverVec P V σ | σ}` contains `x`.
* `ComplexityTheory.goldreichLevin_circuit_inverter`: Non-uniform `CircuitGate` Goldreich–Levin
  hardcore-bit reduction: any size-`s` circuit predicting `⟨x, r⟩` from `(f x, r)` with advantage
  `≥ a / b` yields an explicit `n`-output `CircuitGate` inverter (each bit of size at most
  `(2ˡ - 1) * (s + 1) + (2ˡ - 1)² + (2ˡ - 1) + 2`) that recovers `x` (hence satisfies
  `f (inv (f x)) = f x`) on at least an `a / (2 * b * 2ˡ)` fraction of inputs `x ∈ {0, 1}ⁿ`.
-/

@[expose] public section

namespace ComplexityTheory

section BooleanFourier

/-- Embed `Bool` into `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Project `ZMod 2` back to `Bool` (`1 ↦ true`, `0 ↦ false`). -/
def zmod2ToBool (z : ZMod 2) : Bool :=
  decide (z = 1)

/-- Sign encoding `false ↦ 1`, `true ↦ -1` in `ℤ`. -/
def boolSign (b : Bool) : ℤ :=
  if b then -1 else 1

/-- Bitwise XOR of two `n`-bit Boolean vectors. -/
def vecXor {n : ℕ} (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (u i) (v i)

/-- Standard basis vector `e_i : Fin n → Bool`. -/
def basisVec {n : ℕ} (i : Fin n) : Fin n → Bool :=
  fun j => decide (j = i)

/-- Inner product modulo 2 on `Fin n → Bool`, i.e., `⟨x, r⟩ = ⨁ i, (x i && r i)`. -/
def innerProdBool {n : ℕ} (x r : Fin n → Bool) : Bool :=
  zmod2ToBool (∑ i : Fin n, boolToZMod2 (x i && r i))

/-- Walsh–Hadamard character `χ_x(r) = (-1)^{⟨x, r⟩} ∈ {-1, 1}`. -/
def walshChar {n : ℕ} (x r : Fin n → Bool) : ℤ :=
  boolSign (innerProdBool x r)

/-- Unnormalized integer Fourier / correlation sum `∑ r, boolSign (P r) * χ_x(r) ∈ ℤ`. -/
def fourierSum {n : ℕ} (P : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℤ :=
  ∑ r : Fin n → Bool, boolSign (P r) * walshChar x r

lemma boolToZMod2_zmod2ToBool (z : ZMod 2) : boolToZMod2 (zmod2ToBool z) = z := by
  fin_cases z <;> rfl

lemma zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

lemma zmod2ToBool_add (z₁ z₂ : ZMod 2) :
    zmod2ToBool (z₁ + z₂) = xor (zmod2ToBool z₁) (zmod2ToBool z₂) := by
  fin_cases z₁ <;> fin_cases z₂ <;> rfl

lemma boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

lemma boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> decide

lemma boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> decide

lemma boolSign_zmod2ToBool_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ZMod 2) :
    boolSign (zmod2ToBool (∑ i ∈ s, f i)) = ∏ i ∈ s, boolSign (zmod2ToBool (f i)) := by
  induction s using Finset.induction_on with
  | empty => simp [zmod2ToBool, boolSign]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2ToBool_add, boolSign_xor, ih]

lemma vecXor_comm {n : ℕ} (u v : Fin n → Bool) : vecXor u v = vecXor v u := by
  ext i; simp [vecXor, Bool.xor_comm]

lemma vecXor_assoc {n : ℕ} (u v w : Fin n → Bool) :
    vecXor (vecXor u v) w = vecXor u (vecXor v w) := by
  ext i; simp [vecXor]

lemma vecXor_self_right {n : ℕ} (u t : Fin n → Bool) : vecXor (vecXor u t) t = u := by
  ext i; simp [vecXor]

/-- Shifting by a fixed vector `c` is an involution on `Fin n → Bool`. -/
def vecXorEquiv {n : ℕ} (c : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun u := vecXor c u
  invFun u := vecXor c u
  left_inv u := by ext i; simp [vecXor]
  right_inv u := by ext i; simp [vecXor]

lemma innerProdBool_comm {n : ℕ} (x r : Fin n → Bool) :
    innerProdBool x r = innerProdBool r x := by
  unfold innerProdBool
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Bool.and_comm]

lemma innerProdBool_vecXor_right {n : ℕ} (x r₁ r₂ : Fin n → Bool) :
    innerProdBool x (vecXor r₁ r₂) = xor (innerProdBool x r₁) (innerProdBool x r₂) := by
  unfold innerProdBool
  rw [← zmod2ToBool_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [vecXor, boolToZMod2_and, boolToZMod2_xor, mul_add]

lemma innerProdBool_vecXor_left {n : ℕ} (x₁ x₂ r : Fin n → Bool) :
    innerProdBool (vecXor x₁ x₂) r = xor (innerProdBool x₁ r) (innerProdBool x₂ r) := by
  rw [innerProdBool_comm, innerProdBool_vecXor_right, innerProdBool_comm r x₁,
    innerProdBool_comm r x₂]

lemma innerProdBool_basisVec {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    innerProdBool x (basisVec i) = x i := by
  unfold innerProdBool
  have hsum : ∑ j : Fin n, boolToZMod2 (x j && basisVec i j) = boolToZMod2 (x i) := by
    rw [Finset.sum_eq_single i]
    · simp [basisVec]
    · intro j _ hji
      simp [basisVec, hji, boolToZMod2]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, zmod2ToBool_boolToZMod2]

lemma walshChar_comm {n : ℕ} (x r : Fin n → Bool) : walshChar x r = walshChar r x := by
  simp [walshChar, innerProdBool_comm]

lemma walshChar_mul_left {n : ℕ} (x y r : Fin n → Bool) :
    walshChar x r * walshChar y r = walshChar (vecXor x y) r := by
  simp [walshChar, innerProdBool_vecXor_left, boolSign_xor]

lemma walshChar_eq_prod {n : ℕ} (x r : Fin n → Bool) :
    walshChar x r = ∏ i : Fin n, boolSign (x i && r i) := by
  unfold walshChar innerProdBool
  rw [boolSign_zmod2ToBool_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [zmod2ToBool_boolToZMod2]

/-- Character orthogonality on `{0, 1}ⁿ`:
`∑ r, χ_x(r) * χ_y(r) = if x = y then 2ⁿ else 0`. -/
theorem sum_walshChar_mul {n : ℕ} (x y : Fin n → Bool) :
    ∑ r : Fin n → Bool, walshChar x r * walshChar y r =
      if x = y then (2 ^ n : ℤ) else 0 := by
  have hrew : ∑ r : Fin n → Bool, walshChar x r * walshChar y r =
      ∏ i : Fin n, ∑ b : Bool, boolSign (vecXor x y i && b) := by
    calc ∑ r : Fin n → Bool, walshChar x r * walshChar y r
        = ∑ r : Fin n → Bool, ∏ i : Fin n, boolSign (vecXor x y i && r i) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [walshChar_mul_left, walshChar_eq_prod]
      _ = ∏ i : Fin n, ∑ b : Bool, boolSign (vecXor x y i && b) :=
            (Fintype.prod_sum fun (i : Fin n) (b : Bool) => boolSign (vecXor x y i && b)).symm
  rw [hrew]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have hfac : ∀ i : Fin n, ∑ b : Bool, boolSign (vecXor x x i && b) = 2 := by
      intro i
      simp [vecXor, boolSign]
    rw [Finset.prod_congr rfl fun i _ => hfac i]
    simp
  · rw [if_neg hxy]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    have hxor : vecXor x y i₀ = true := by
      unfold vecXor
      cases hx : x i₀ <;> cases hy : y i₀ <;> simp_all
    rw [hxor]
    decide

/-- **Exact Integer Parseval Identity** on `{0, 1}ⁿ`:
`∑ x, (fourierSum P x)² = (2ⁿ)²`. -/
theorem parseval_fourierSum {n : ℕ} (P : (Fin n → Bool) → Bool) :
    ∑ x : Fin n → Bool, (fourierSum P x) ^ 2 = ((2 ^ n : ℤ)) ^ 2 := by
  have hexpand : ∀ x : Fin n → Bool,
      (fourierSum P x) ^ 2 =
        ∑ r₁ : Fin n → Bool, ∑ r₂ : Fin n → Bool,
          boolSign (P r₁) * boolSign (P r₂) * (walshChar r₁ x * walshChar r₂ x) := by
    intro x
    unfold fourierSum
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r₂ _
    rw [walshChar_comm x r₁, walshChar_comm x r₂]
    ring
  calc ∑ x : Fin n → Bool, (fourierSum P x) ^ 2
      = ∑ x : Fin n → Bool, ∑ r₁ : Fin n → Bool, ∑ r₂ : Fin n → Bool,
          boolSign (P r₁) * boolSign (P r₂) * (walshChar r₁ x * walshChar r₂ x) :=
        Finset.sum_congr rfl fun x _ => hexpand x
    _ = ∑ r₁ : Fin n → Bool, ∑ r₂ : Fin n → Bool,
          boolSign (P r₁) * boolSign (P r₂) *
            ∑ x : Fin n → Bool, walshChar r₁ x * walshChar r₂ x := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r₂ _
        rw [Finset.mul_sum]
    _ = ∑ r₁ : Fin n → Bool, ∑ r₂ : Fin n → Bool,
          boolSign (P r₁) * boolSign (P r₂) * (if r₁ = r₂ then (2 ^ n : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro r₁ _
        apply Finset.sum_congr rfl
        intro r₂ _
        rw [sum_walshChar_mul]
    _ = ∑ r₁ : Fin n → Bool, (2 ^ n : ℤ) := by
        apply Finset.sum_congr rfl
        intro r₁ _
        rw [Finset.sum_eq_single r₁]
        · simp [boolSign_sq]
        · intro r₂ _ hne
          rw [if_neg (Ne.symm hne), mul_zero]
        · intro h; exact absurd (Finset.mem_univ r₁) h
    _ = ((2 ^ n : ℤ)) ^ 2 := by
        simp [sq]

/-- **Goldreich–Levin / Kushilevitz–Mansour Heavy Fourier List-Size Bound**:
At most `(b / a)²` strings `x ∈ {0, 1}ⁿ` satisfy `|fourierSum P x| ≥ (a / b) * 2ⁿ`
(stated division-free in `ℕ`/`ℤ`: `heavy.card * a² ≤ b²`). -/
theorem goldreichLevin_heavy_card_le {n a b : ℕ} (P : (Fin n → Bool) → Bool) :
    (Finset.univ.filter fun x : Fin n → Bool =>
      (a : ℤ) * (2 ^ n : ℤ) ≤ (b : ℤ) * |fourierSum P x|).card * a ^ 2 ≤ b ^ 2 := by
  let heavy := Finset.univ.filter fun x : Fin n → Bool =>
    (a : ℤ) * (2 ^ n : ℤ) ≤ (b : ℤ) * |fourierSum P x|
  have hsq_le : ∀ x ∈ heavy,
      ((a : ℤ) ^ 2 * ((2 ^ n : ℤ)) ^ 2) ≤ (b : ℤ) ^ 2 * (fourierSum P x) ^ 2 := by
    intro x hx
    simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hnonneg : 0 ≤ (a : ℤ) * (2 ^ n : ℤ) := by positivity
    have hsq := mul_self_le_mul_self hnonneg hx
    have habs : |fourierSum P x| * |fourierSum P x| = (fourierSum P x) ^ 2 := by
      rw [← sq, sq_abs]
    calc (a : ℤ) ^ 2 * (2 ^ n : ℤ) ^ 2
        = ((a : ℤ) * (2 ^ n : ℤ)) * ((a : ℤ) * (2 ^ n : ℤ)) := by ring
      _ ≤ ((b : ℤ) * |fourierSum P x|) * ((b : ℤ) * |fourierSum P x|) := hsq
      _ = (b : ℤ) ^ 2 * (|fourierSum P x| * |fourierSum P x|) := by ring
      _ = (b : ℤ) ^ 2 * (fourierSum P x) ^ 2 := by rw [habs]
  have hsum :
      (heavy.card : ℤ) * ((a : ℤ) ^ 2 * ((2 ^ n : ℤ)) ^ 2) ≤
        (b : ℤ) ^ 2 * ((2 ^ n : ℤ)) ^ 2 := by
    calc (heavy.card : ℤ) * ((a : ℤ) ^ 2 * ((2 ^ n : ℤ)) ^ 2)
        = ∑ _x ∈ heavy, ((a : ℤ) ^ 2 * ((2 ^ n : ℤ)) ^ 2) := by simp
      _ ≤ ∑ x ∈ heavy, (b : ℤ) ^ 2 * (fourierSum P x) ^ 2 := Finset.sum_le_sum hsq_le
      _ ≤ ∑ x : Fin n → Bool, (b : ℤ) ^ 2 * (fourierSum P x) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun x => by positivity
      _ = (b : ℤ) ^ 2 * ∑ x : Fin n → Bool, (fourierSum P x) ^ 2 := by rw [Finset.mul_sum]
      _ = (b : ℤ) ^ 2 * ((2 ^ n : ℤ)) ^ 2 := by rw [parseval_fourierSum]
  have hpos : (0 : ℤ) < ((2 ^ n : ℤ)) ^ 2 := by positivity
  have hcancel : (heavy.card : ℤ) * (a : ℤ) ^ 2 ≤ (b : ℤ) ^ 2 := by
    have hmul : ((heavy.card : ℤ) * (a : ℤ) ^ 2) * ((2 ^ n : ℤ)) ^ 2 ≤
        (b : ℤ) ^ 2 * ((2 ^ n : ℤ)) ^ 2 := by linarith
    exact le_of_mul_le_mul_right hmul hpos
  exact_mod_cast hcancel

end BooleanFourier

section RackoffRecovery

/-- All nonempty subsets of `Fin l` (cardinality `2ˡ - 1`). -/
def nonEmptySubsets (l : ℕ) : Finset (Finset (Fin l)) :=
  Finset.univ.filter Finset.Nonempty

lemma card_nonEmptySubsets (l : ℕ) : (nonEmptySubsets l).card = 2 ^ l - 1 := by
  have hEq : nonEmptySubsets l = (Finset.univ : Finset (Finset (Fin l))).erase ∅ := by
    ext S
    simp [nonEmptySubsets, Finset.nonempty_iff_ne_empty]
  rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

/-- XOR of the rows indexed by `S : Finset (Fin l)` of matrix `V : Fin l → Fin n → Bool`. -/
def subsetXorVec {l n : ℕ} (V : Fin l → Fin n → Bool) (S : Finset (Fin l)) : Fin n → Bool :=
  fun i => zmod2ToBool (∑ j ∈ S, boolToZMod2 (V j i))

/-- XOR of the entries of `σ : Fin l → Bool` indexed by `S : Finset (Fin l)`. -/
def subsetXorBit {l : ℕ} (σ : Fin l → Bool) (S : Finset (Fin l)) : Bool :=
  zmod2ToBool (∑ j ∈ S, boolToZMod2 (σ j))

lemma innerProdBool_subsetXorVec {l n : ℕ} (x : Fin n → Bool)
    (V : Fin l → Fin n → Bool) (S : Finset (Fin l)) :
    innerProdBool x (subsetXorVec V S) =
      subsetXorBit (fun j => innerProdBool x (V j)) S := by
  unfold innerProdBool subsetXorVec subsetXorBit
  congr 1
  calc ∑ i : Fin n, boolToZMod2 (x i && zmod2ToBool (∑ j ∈ S, boolToZMod2 (V j i)))
      = ∑ i : Fin n, boolToZMod2 (x i) * ∑ j ∈ S, boolToZMod2 (V j i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [boolToZMod2_and, boolToZMod2_zmod2ToBool]
    _ = ∑ i : Fin n, ∑ j ∈ S, boolToZMod2 (x i) * boolToZMod2 (V j i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
    _ = ∑ j ∈ S, ∑ i : Fin n, boolToZMod2 (x i) * boolToZMod2 (V j i) := Finset.sum_comm
    _ = ∑ j ∈ S, boolToZMod2 (zmod2ToBool (∑ i : Fin n, boolToZMod2 (x i && V j i))) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [boolToZMod2_zmod2ToBool]
          apply Finset.sum_congr rfl
          intro i _
          rw [boolToZMod2_and]

/-- Involution shifting row `j` of matrix `V` by vector `t`. -/
def shiftRowEquiv {l n : ℕ} (j : Fin l) (t : Fin n → Bool) :
    (Fin l → Fin n → Bool) ≃ (Fin l → Fin n → Bool) where
  toFun V := Function.update V j (vecXor (V j) t)
  invFun V := Function.update V j (vecXor (V j) t)
  left_inv V := by
    ext k i
    by_cases hk : k = j
    · subst hk; simp [vecXor]
    · simp [hk]
  right_inv V := by
    ext k i
    by_cases hk : k = j
    · subst hk; simp [vecXor]
    · simp [hk]

lemma subsetXorVec_shiftRow_mem {l n : ℕ} (V : Fin l → Fin n → Bool) (S : Finset (Fin l))
    {j : Fin l} (hj : j ∈ S) (t : Fin n → Bool) :
    subsetXorVec (shiftRowEquiv j t V) S = vecXor (subsetXorVec V S) t := by
  ext i
  unfold subsetXorVec vecXor
  rw [← zmod2ToBool_boolToZMod2 (t i), ← zmod2ToBool_add]
  congr 1
  rw [← Finset.add_sum_erase S _ hj, ← Finset.add_sum_erase S (fun k => boolToZMod2 (V k i)) hj]
  have hrest :
      ∑ k ∈ S.erase j, boolToZMod2 ((shiftRowEquiv j t V) k i) =
        ∑ k ∈ S.erase j, boolToZMod2 (V k i) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [shiftRowEquiv, hkj]
  rw [hrest]
  simp only [shiftRowEquiv, Equiv.coe_fn_mk, Function.update_self, vecXor, boolToZMod2_xor]
  ring

lemma subsetXorVec_shiftRow_not_mem {l n : ℕ} (V : Fin l → Fin n → Bool) (S : Finset (Fin l))
    {j : Fin l} (hj : j ∉ S) (t : Fin n → Bool) :
    subsetXorVec (shiftRowEquiv j t V) S = subsetXorVec V S := by
  ext i
  unfold subsetXorVec
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≠ j := fun h => hj (h ▸ hk)
  simp [shiftRowEquiv, hkj]

/-- Uniformity of `subsetXorVec V S` for any nonempty subset `S ⊆ Fin l`. -/
lemma sum_subsetXorVec_uniform {l n : ℕ} {S : Finset (Fin l)} (hS : S.Nonempty)
    (g : (Fin n → Bool) → ℤ) :
    (2 ^ n : ℤ) * ∑ V : Fin l → Fin n → Bool, g (subsetXorVec V S) =
      (Fintype.card (Fin l → Fin n → Bool) : ℤ) * ∑ u : Fin n → Bool, g u := by
  obtain ⟨j₁, hj₁⟩ := hS
  calc (2 ^ n : ℤ) * ∑ V : Fin l → Fin n → Bool, g (subsetXorVec V S)
      = ∑ _t : Fin n → Bool, ∑ V : Fin l → Fin n → Bool, g (subsetXorVec V S) := by
          simp
    _ = ∑ t : Fin n → Bool, ∑ V : Fin l → Fin n → Bool,
          g (subsetXorVec (shiftRowEquiv j₁ t V) S) := by
          apply Finset.sum_congr rfl
          intro t _
          exact (Equiv.sum_comp (shiftRowEquiv j₁ t) (fun V => g (subsetXorVec V S))).symm
    _ = ∑ t : Fin n → Bool, ∑ V : Fin l → Fin n → Bool,
          g (vecXor (subsetXorVec V S) t) := by
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro V _
          rw [subsetXorVec_shiftRow_mem V S hj₁ t]
    _ = ∑ V : Fin l → Fin n → Bool, ∑ t : Fin n → Bool,
          g (vecXor (subsetXorVec V S) t) := Finset.sum_comm
    _ = ∑ _V : Fin l → Fin n → Bool, ∑ u : Fin n → Bool, g u := by
          apply Finset.sum_congr rfl
          intro V _
          exact Equiv.sum_comp (vecXorEquiv (subsetXorVec V S)) g
    _ = (Fintype.card (Fin l → Fin n → Bool) : ℤ) * ∑ u : Fin n → Bool, g u := by simp

/-- Pairwise independence of `(subsetXorVec V S₁, subsetXorVec V S₂)` for distinct nonempty
subsets `S₁ ≠ S₂ ⊆ Fin l`. -/
lemma sum_subsetXorVec_pairwise {l n : ℕ} {S₁ S₂ : Finset (Fin l)}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hne : S₁ ≠ S₂)
    (g : (Fin n → Bool) → (Fin n → Bool) → ℤ) :
    (2 ^ n : ℤ) * ((2 ^ n : ℤ) *
        ∑ V : Fin l → Fin n → Bool, g (subsetXorVec V S₁) (subsetXorVec V S₂)) =
      (Fintype.card (Fin l → Fin n → Bool) : ℤ) *
        ∑ u : Fin n → Bool, ∑ v : Fin n → Bool, g u v := by
  -- Helper proving the claim assuming `∃ j₁ ∈ S₁, j₁ ∉ S₂`.
  have haux : ∀ {A B : Finset (Fin l)} (hB : B.Nonempty) (hdiff : ∃ j₁ ∈ A, j₁ ∉ B)
      (h : (Fin n → Bool) → (Fin n → Bool) → ℤ),
      (2 ^ n : ℤ) * ((2 ^ n : ℤ) *
          ∑ V : Fin l → Fin n → Bool, h (subsetXorVec V A) (subsetXorVec V B)) =
        (Fintype.card (Fin l → Fin n → Bool) : ℤ) *
          ∑ u : Fin n → Bool, ∑ v : Fin n → Bool, h u v := by
    intro A B hB ⟨j₁, hj₁A, hj₁B⟩ h
    obtain ⟨j₂, hj₂B⟩ := hB
    calc (2 ^ n : ℤ) * ((2 ^ n : ℤ) *
            ∑ V : Fin l → Fin n → Bool, h (subsetXorVec V A) (subsetXorVec V B))
        = ∑ _t₂ : Fin n → Bool, ∑ _t₁ : Fin n → Bool,
            ∑ V : Fin l → Fin n → Bool, h (subsetXorVec V A) (subsetXorVec V B) := by
              simp
      _ = ∑ t₂ : Fin n → Bool, ∑ t₁ : Fin n → Bool, ∑ V : Fin l → Fin n → Bool,
            h (subsetXorVec (shiftRowEquiv j₁ t₁ (shiftRowEquiv j₂ t₂ V)) A)
              (subsetXorVec (shiftRowEquiv j₁ t₁ (shiftRowEquiv j₂ t₂ V)) B) := by
              apply Finset.sum_congr rfl
              intro t₂ _
              apply Finset.sum_congr rfl
              intro t₁ _
              exact (Equiv.sum_comp ((shiftRowEquiv j₂ t₂).trans (shiftRowEquiv j₁ t₁))
                (fun V => h (subsetXorVec V A) (subsetXorVec V B))).symm
      _ = ∑ t₂ : Fin n → Bool, ∑ t₁ : Fin n → Bool, ∑ V : Fin l → Fin n → Bool,
            h (vecXor (subsetXorVec (shiftRowEquiv j₂ t₂ V) A) t₁)
              (vecXor (subsetXorVec V B) t₂) := by
              apply Finset.sum_congr rfl
              intro t₂ _
              apply Finset.sum_congr rfl
              intro t₁ _
              apply Finset.sum_congr rfl
              intro V _
              rw [subsetXorVec_shiftRow_mem _ A hj₁A t₁,
                subsetXorVec_shiftRow_not_mem _ B hj₁B t₁,
                subsetXorVec_shiftRow_mem V B hj₂B t₂]
      _ = ∑ t₂ : Fin n → Bool, ∑ V : Fin l → Fin n → Bool, ∑ t₁ : Fin n → Bool,
            h (vecXor (subsetXorVec (shiftRowEquiv j₂ t₂ V) A) t₁)
              (vecXor (subsetXorVec V B) t₂) := by
              apply Finset.sum_congr rfl
              intro t₂ _
              exact Finset.sum_comm
      _ = ∑ t₂ : Fin n → Bool, ∑ V : Fin l → Fin n → Bool, ∑ u : Fin n → Bool,
            h u (vecXor (subsetXorVec V B) t₂) := by
              apply Finset.sum_congr rfl
              intro t₂ _
              apply Finset.sum_congr rfl
              intro V _
              exact Equiv.sum_comp (vecXorEquiv (subsetXorVec (shiftRowEquiv j₂ t₂ V) A))
                (fun u => h u (vecXor (subsetXorVec V B) t₂))
      _ = ∑ V : Fin l → Fin n → Bool, ∑ t₂ : Fin n → Bool, ∑ u : Fin n → Bool,
            h u (vecXor (subsetXorVec V B) t₂) := Finset.sum_comm
      _ = ∑ _V : Fin l → Fin n → Bool, ∑ v : Fin n → Bool, ∑ u : Fin n → Bool, h u v := by
              apply Finset.sum_congr rfl
              intro V _
              exact Equiv.sum_comp (vecXorEquiv (subsetXorVec V B)) (fun v => ∑ u, h u v)
      _ = (Fintype.card (Fin l → Fin n → Bool) : ℤ) *
            ∑ u : Fin n → Bool, ∑ v : Fin n → Bool, h u v := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm]
  by_cases hsub : S₁ ⊆ S₂
  · have hnot : ¬(S₂ ⊆ S₁) := fun h => hne (Finset.Subset.antisymm hsub h)
    rw [Finset.not_subset] at hnot
    have hres := haux hS₁ hnot (fun v u => g u v)
    rw [Finset.sum_comm] at hres
    exact hres
  · rw [Finset.not_subset] at hsub
    exact haux hS₂ hsub g

/-- Given oracle `P`, basis matrix `V`, and guess `σ : Fin l → Bool` for `⟨x, V j⟩`, recover
bit `i` of `x` by majority vote over all `2ˡ - 1` nonempty subsets `S ⊆ Fin l`. -/
def glRecoverBit {l n : ℕ} (P : (Fin n → Bool) → Bool)
    (V : Fin l → Fin n → Bool) (σ : Fin l → Bool) (i : Fin n) : Bool :=
  let nonEmpty := nonEmptySubsets l
  let votesTrue := nonEmpty.filter fun S =>
    xor (P (vecXor (subsetXorVec V S) (basisVec i))) (subsetXorBit σ S)
  decide (nonEmpty.card ≤ 2 * votesTrue.card)

/-- Full candidate string recovered from `(V, σ)`. -/
def glRecoverVec {l n : ℕ} (P : (Fin n → Bool) → Bool)
    (V : Fin l → Fin n → Bool) (σ : Fin l → Bool) : Fin n → Bool :=
  fun i => glRecoverBit P V σ i

/-- **Goldreich–Levin Pairwise-Independent List-Decoding Theorem (Rackoff's Proof)**:
If `P : (Fin n → Bool) → Bool` predicts `⟨x, r⟩` with advantage at least `a / b`
(i.e. `(b + 2 * a) * 2ⁿ ≤ 2 * b * |{r | P r = ⟨x, r⟩}|`), and `l ≥ 1` satisfies
`n * b² ≤ 2 * (2ˡ - 1) * a²`, then for at least `1/2` of all matrices `V : Fin l → Fin n → Bool`,
the `2ˡ`-element candidate list `{glRecoverVec P V σ | σ}` contains `x`. -/
theorem goldreichLevin_list_decode {l n a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (P : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (hadv : (b + 2 * a) * 2 ^ n ≤
      2 * b * (Finset.univ.filter fun r : Fin n → Bool => P r = innerProdBool x r).card)
    (hm : n * b ^ 2 ≤ 2 * (2 ^ l - 1) * a ^ 2) :
    Fintype.card (Fin l → Fin n → Bool) ≤
      2 * (Finset.univ.filter fun V : Fin l → Fin n → Bool =>
        ∃ σ : Fin l → Bool, glRecoverVec P V σ = x).card := by
  let nonEmpty := nonEmptySubsets l
  let m : ℕ := nonEmpty.card
  have hm_eq : m = 2 ^ l - 1 := card_nonEmptySubsets l
  have hm_pos : 0 < m := by
    rw [hm_eq]
    have h2l : 2 ≤ 2 ^ l := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hl
      simpa using this
    omega
  let N : ℤ := (Fintype.card (Fin l → Fin n → Bool) : ℤ)
  let M : ℤ := (2 ^ n : ℤ)
  let c : ℤ := ((Finset.univ.filter fun r : Fin n → Bool => P r = innerProdBool x r).card : ℤ)
  have hc_le : c ≤ M := by
    have h1 : (Finset.univ.filter fun r : Fin n → Bool => P r = innerProdBool x r).card ≤
        Fintype.card (Fin n → Bool) := Finset.card_le_univ _
    have h2 : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    dsimp only [c, M]
    exact_mod_cast h2 ▸ h1
  have hc_nonneg : 0 ≤ c := by positivity
  have hM_pos : 0 < M := by positivity
  let σTrue : (Fin l → Fin n → Bool) → (Fin l → Bool) := fun V j => innerProdBool x (V j)
  let badAt : Fin n → Finset (Fin l → Fin n → Bool) := fun i =>
    Finset.univ.filter fun V => glRecoverBit P V (σTrue V) i ≠ x i
  -- Bound failure count for each coordinate `i : Fin n` via exact integer Chebyshev inequality.
  have hbad_coord : ∀ i : Fin n,
      ((badAt i).card : ℤ) * (4 * (a : ℤ) ^ 2 * (m : ℤ)) ≤ N * (b : ℤ) ^ 2 := by
    intro i
    let q : (Fin n → Bool) → ℤ := fun r =>
      if P (vecXor r (basisVec i)) = innerProdBool x (vecXor r (basisVec i)) then 1 else 0
    have hsum_q : ∑ r : Fin n → Bool, q r = c := by
      have hshift : ∑ r : Fin n → Bool, q r =
          ∑ u : Fin n → Bool, (if P u = innerProdBool x u then (1 : ℤ) else 0) := by
        have := Equiv.sum_comp (vecXorEquiv (basisVec i))
          (fun u => if P u = innerProdBool x u then (1 : ℤ) else 0)
        simpa [q, vecXorEquiv, vecXor_comm] using this
      rw [hshift]
      simp [c, Finset.sum_boole]
    have hq_sq : ∀ r, q r * q r = q r := by
      intro r; unfold q; split_ifs <;> norm_num
    let Z : (Fin l → Fin n → Bool) → ℤ := fun V =>
      ∑ S ∈ nonEmpty, q (subsetXorVec V S)
    -- First moment: `M * ∑ V, Z V = m * N * c`.
    have hfirst : M * ∑ V : Fin l → Fin n → Bool, Z V = (m : ℤ) * N * c := by
      calc M * ∑ V : Fin l → Fin n → Bool, Z V
          = ∑ S ∈ nonEmpty, M * ∑ V : Fin l → Fin n → Bool, q (subsetXorVec V S) := by
              simp only [Z]
              rw [Finset.sum_comm, Finset.mul_sum]
        _ = ∑ _S ∈ nonEmpty, N * c := by
              apply Finset.sum_congr rfl
              intro S hS
              have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
              rw [sum_subsetXorVec_uniform hSne q, hsum_q]
        _ = (m : ℤ) * N * c := by simp [m]; ring
    -- Second moment: `M² * ∑ V, (Z V)² = M * m * N * c + m * (m - 1) * N * c²`.
    have hsecond : M ^ 2 * ∑ V : Fin l → Fin n → Bool, (Z V) ^ 2 =
        M * (m : ℤ) * N * c + (m : ℤ) * ((m : ℤ) - 1) * N * c ^ 2 := by
      have hexp : ∑ V : Fin l → Fin n → Bool, (Z V) ^ 2 =
          ∑ S₁ ∈ nonEmpty, ∑ S₂ ∈ nonEmpty,
            ∑ V : Fin l → Fin n → Bool, q (subsetXorVec V S₁) * q (subsetXorVec V S₂) := by
        calc ∑ V : Fin l → Fin n → Bool, (Z V) ^ 2
            = ∑ V : Fin l → Fin n → Bool, ∑ S₁ ∈ nonEmpty, ∑ S₂ ∈ nonEmpty,
                q (subsetXorVec V S₁) * q (subsetXorVec V S₂) := by
                  apply Finset.sum_congr rfl
                  intro V _
                  simp only [Z, sq, Finset.sum_mul, Finset.mul_sum]
                  exact Finset.sum_comm
          _ = ∑ S₁ ∈ nonEmpty, ∑ S₂ ∈ nonEmpty,
                ∑ V : Fin l → Fin n → Bool, q (subsetXorVec V S₁) * q (subsetXorVec V S₂) := by
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro S₁ _
                  rw [Finset.sum_comm]
      rw [hexp, Finset.mul_sum]
      have hinner : ∀ S₁ ∈ nonEmpty,
          M ^ 2 * ∑ S₂ ∈ nonEmpty,
              ∑ V : Fin l → Fin n → Bool, q (subsetXorVec V S₁) * q (subsetXorVec V S₂) =
            M * N * c + ((m : ℤ) - 1) * N * c ^ 2 := by
        intro S₁ hS₁
        have hS₁ne : S₁.Nonempty := (Finset.mem_filter.mp hS₁).2
        rw [← Finset.add_sum_erase nonEmpty _ hS₁, mul_add]
        have hdiag :
            M ^ 2 * ∑ V : Fin l → Fin n → Bool, q (subsetXorVec V S₁) * q (subsetXorVec V S₁) =
              M * N * c := by
          have hqeq : (fun V => q (subsetXorVec V S₁) * q (subsetXorVec V S₁)) =
              (fun V => q (subsetXorVec V S₁)) := funext fun V => hq_sq _
          rw [hqeq, sq, mul_assoc, sum_subsetXorVec_uniform hS₁ne q, hsum_q]
          ring
        have hoff :
            M ^ 2 * ∑ S₂ ∈ nonEmpty.erase S₁,
                ∑ V : Fin l → Fin n → Bool, q (subsetXorVec V S₁) * q (subsetXorVec V S₂) =
              ((m : ℤ) - 1) * N * c ^ 2 := by
          rw [Finset.mul_sum]
          have hterm : ∀ S₂ ∈ nonEmpty.erase S₁,
              M ^ 2 * ∑ V : Fin l → Fin n → Bool,
                  q (subsetXorVec V S₁) * q (subsetXorVec V S₂) = N * c ^ 2 := by
            intro S₂ hS₂
            have hne : S₁ ≠ S₂ := (Finset.mem_erase.mp hS₂).1.symm
            have hS₂ne : S₂.Nonempty := (Finset.mem_filter.mp (Finset.mem_erase.mp hS₂).2).2
            rw [sq, mul_assoc, sum_subsetXorVec_pairwise hS₁ne hS₂ne hne (fun u v => q u * q v)]
            have hprod : ∑ u : Fin n → Bool, ∑ v : Fin n → Bool, q u * q v = c ^ 2 := by
              calc ∑ u : Fin n → Bool, ∑ v : Fin n → Bool, q u * q v
                  = ∑ u : Fin n → Bool, q u * ∑ v : Fin n → Bool, q v := by
                      apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
                _ = (∑ u : Fin n → Bool, q u) * (∑ v : Fin n → Bool, q v) := by
                      rw [← Finset.sum_mul]
                _ = c ^ 2 := by rw [hsum_q, sq]
            rw [hprod]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hS₁,
            nsmul_eq_mul]
          have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
          change ((m - 1 : ℕ) : ℤ) * (N * c ^ 2) = ((m : ℤ) - 1) * N * c ^ 2
          rw [hcast]
          ring
        rw [hdiag, hoff]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
      change (m : ℤ) * (M * N * c + ((m : ℤ) - 1) * N * c ^ 2) = _
      ring
    -- Exact variance bound: `4 * ∑ V, (M * Z V - m * c)² ≤ N * m * M²`.
    have hvar : 4 * ∑ V : Fin l → Fin n → Bool, (M * Z V - (m : ℤ) * c) ^ 2 ≤
        N * (m : ℤ) * M ^ 2 := by
      have hvar_eq : ∑ V : Fin l → Fin n → Bool, (M * Z V - (m : ℤ) * c) ^ 2 =
          N * (m : ℤ) * c * (M - c) := by
        have hexp2 : ∑ V : Fin l → Fin n → Bool, (M * Z V - (m : ℤ) * c) ^ 2 =
            M ^ 2 * (∑ V, (Z V) ^ 2) - 2 * (m : ℤ) * c * (M * ∑ V, Z V) +
              N * ((m : ℤ) * c) ^ 2 := by
          have h1 : ∀ V : Fin l → Fin n → Bool,
              (M * Z V - (m : ℤ) * c) ^ 2 =
                M ^ 2 * (Z V) ^ 2 - 2 * (m : ℤ) * c * (M * Z V) + ((m : ℤ) * c) ^ 2 := by
            intro V; ring
          simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
        rw [hexp2, hsecond, hfirst]
        ring
      rw [hvar_eq]
      have hquad : 4 * c * (M - c) ≤ M ^ 2 := by nlinarith [sq_nonneg (M - 2 * c)]
      have hNm : 0 ≤ N * (m : ℤ) := by positivity
      nlinarith
    -- On every `V ∈ badAt i`, majority vote fails, so `2 * Z V ≤ m`.
    have hbad_dev : ∀ V ∈ badAt i,
        4 * (a : ℤ) ^ 2 * (m : ℤ) ^ 2 * M ^ 2 ≤
          4 * (b : ℤ) ^ 2 * (M * Z V - (m : ℤ) * c) ^ 2 := by
      intro V hV
      simp only [badAt, Finset.mem_filter, Finset.mem_univ, true_and] at hV
      -- Relate `Z V` to the votes that agree with `x i`.
      have hvote_iff : ∀ S ∈ nonEmpty,
          (xor (P (vecXor (subsetXorVec V S) (basisVec i))) (subsetXorBit (σTrue V) S) = x i) ↔
            (P (vecXor (subsetXorVec V S) (basisVec i)) =
              innerProdBool x (vecXor (subsetXorVec V S) (basisVec i))) := by
        intro S _
        have hlin : innerProdBool x (vecXor (subsetXorVec V S) (basisVec i)) =
            xor (subsetXorBit (σTrue V) S) (x i) := by
          rw [innerProdBool_vecXor_right, innerProdBool_subsetXorVec, innerProdBool_basisVec]
        rw [hlin]
        cases P (vecXor (subsetXorVec V S) (basisVec i)) <;>
          cases subsetXorBit (σTrue V) S <;> cases x i <;> decide
      have hZ_eq_card : Z V =
          ((nonEmpty.filter fun S =>
            xor (P (vecXor (subsetXorVec V S) (basisVec i)))
              (subsetXorBit (σTrue V) S) = x i).card : ℤ) := by
        have hfilt : (nonEmpty.filter fun S =>
            xor (P (vecXor (subsetXorVec V S) (basisVec i)))
              (subsetXorBit (σTrue V) S) = x i) =
            (nonEmpty.filter fun S =>
              P (vecXor (subsetXorVec V S) (basisVec i)) =
                innerProdBool x (vecXor (subsetXorVec V S) (basisVec i))) := by
          ext S
          simp only [Finset.mem_filter]
          exact and_congr_right fun hS => hvote_iff S hS
        rw [hfilt]
        simp [Z, q, Finset.sum_boole]
      have hZ_le : 2 * Z V ≤ (m : ℤ) := by
        let votesTrue := nonEmpty.filter fun S =>
          xor (P (vecXor (subsetXorVec V S) (basisVec i))) (subsetXorBit (σTrue V) S) = true
        let votesFalse := nonEmpty.filter fun S =>
          xor (P (vecXor (subsetXorVec V S) (basisVec i))) (subsetXorBit (σTrue V) S) = false
        have hsum_votes : votesTrue.card + votesFalse.card = m := by
          have hdisj : Disjoint votesTrue votesFalse := by
            rw [Finset.disjoint_filter]
            intro S _ h1 h2; simp [h1] at h2
          have hunion : votesTrue ∪ votesFalse = nonEmpty := by
            ext S
            simp only [votesTrue, votesFalse, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
            · intro hS
              cases xor (P (vecXor (subsetXorVec V S) (basisVec i))) (subsetXorBit (σTrue V) S)
              · exact Or.inr ⟨hS, rfl⟩
              · exact Or.inl ⟨hS, rfl⟩
          have := Finset.card_union_of_disjoint hdisj
          rw [hunion] at this
          exact this.symm
        cases hx : x i
        · -- `x i = false`, so `glRecoverBit = true`, i.e., `m ≤ 2 * votesTrue.card`
          rw [hx] at hV hZ_eq_card
          have hmaj : m ≤ 2 * votesTrue.card := by
            unfold glRecoverBit at hV
            simpa [nonEmpty, votesTrue, m] using hV
          rw [hZ_eq_card]
          change 2 * (votesFalse.card : ℤ) ≤ (m : ℤ)
          omega
        · -- `x i = true`, so `glRecoverBit = false`, i.e., `2 * votesTrue.card < m`
          rw [hx] at hV hZ_eq_card
          have hmaj : ¬(m ≤ 2 * votesTrue.card) := by
            unfold glRecoverBit at hV
            simpa [nonEmpty, votesTrue, m] using hV
          rw [hZ_eq_card]
          change 2 * (votesTrue.card : ℤ) ≤ (m : ℤ)
          omega
      have hadv_int : ((b : ℤ) + 2 * (a : ℤ)) * M ≤ 2 * (b : ℤ) * c := by
        dsimp only [M, c]
        exact_mod_cast hadv
      have hdev : (a : ℤ) * (m : ℤ) * M ≤ (b : ℤ) * ((m : ℤ) * c - M * Z V) := by
        have h2 : 2 * ((a : ℤ) * (m : ℤ) * M) ≤ 2 * ((b : ℤ) * ((m : ℤ) * c - M * Z V)) := by
          have hm0 : (0 : ℤ) ≤ (m : ℤ) := by positivity
          have hbM0 : (0 : ℤ) ≤ (b : ℤ) * M := by positivity
          nlinarith
        linarith
      have hdev_nonneg : 0 ≤ (a : ℤ) * (m : ℤ) * M := by positivity
      have hsq := mul_self_le_mul_self hdev_nonneg hdev
      have hsq' : (a : ℤ) ^ 2 * (m : ℤ) ^ 2 * M ^ 2 ≤
          (b : ℤ) ^ 2 * (M * Z V - (m : ℤ) * c) ^ 2 := by
        calc (a : ℤ) ^ 2 * (m : ℤ) ^ 2 * M ^ 2
            = ((a : ℤ) * (m : ℤ) * M) * ((a : ℤ) * (m : ℤ) * M) := by ring
          _ ≤ ((b : ℤ) * ((m : ℤ) * c - M * Z V)) * ((b : ℤ) * ((m : ℤ) * c - M * Z V)) := hsq
          _ = (b : ℤ) ^ 2 * (M * Z V - (m : ℤ) * c) ^ 2 := by ring
      linarith
    have hmarkov :
        ((badAt i).card : ℤ) * (4 * (a : ℤ) ^ 2 * (m : ℤ) ^ 2 * M ^ 2) ≤
          (b : ℤ) ^ 2 * (N * (m : ℤ) * M ^ 2) := by
      calc ((badAt i).card : ℤ) * (4 * (a : ℤ) ^ 2 * (m : ℤ) ^ 2 * M ^ 2)
          = ∑ _V ∈ badAt i, (4 * (a : ℤ) ^ 2 * (m : ℤ) ^ 2 * M ^ 2) := by simp
        _ ≤ ∑ V ∈ badAt i, 4 * (b : ℤ) ^ 2 * (M * Z V - (m : ℤ) * c) ^ 2 :=
              Finset.sum_le_sum hbad_dev
        _ ≤ ∑ V : Fin l → Fin n → Bool, 4 * (b : ℤ) ^ 2 * (M * Z V - (m : ℤ) * c) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun V => by positivity
        _ = (b : ℤ) ^ 2 * (4 * ∑ V : Fin l → Fin n → Bool, (M * Z V - (m : ℤ) * c) ^ 2) := by
              rw [← Finset.mul_sum]; ring
        _ ≤ (b : ℤ) ^ 2 * (N * (m : ℤ) * M ^ 2) := by
              exact mul_le_mul_of_nonneg_left hvar (by positivity)
    have hpos_cancel : (0 : ℤ) < (m : ℤ) * M ^ 2 := by positivity
    have hmul : (((badAt i).card : ℤ) * (4 * (a : ℤ) ^ 2 * (m : ℤ))) * ((m : ℤ) * M ^ 2) ≤
        (N * (b : ℤ) ^ 2) * ((m : ℤ) * M ^ 2) := by linarith
    exact le_of_mul_le_mul_right hmul hpos_cancel
  -- Union bound over all `i : Fin n`.
  let badAll := Finset.univ.biUnion badAt
  have hbadAll_le :
      (badAll.card : ℤ) * (4 * (a : ℤ) ^ 2 * (m : ℤ)) ≤ (n : ℤ) * (N * (b : ℤ) ^ 2) := by
    calc (badAll.card : ℤ) * (4 * (a : ℤ) ^ 2 * (m : ℤ))
        ≤ (∑ i : Fin n, ((badAt i).card : ℤ)) * (4 * (a : ℤ) ^ 2 * (m : ℤ)) := by
            have hbi : badAll.card ≤ ∑ i : Fin n, (badAt i).card := Finset.card_biUnion_le
            have hbi_int : (badAll.card : ℤ) ≤ ∑ i : Fin n, ((badAt i).card : ℤ) := by
              exact_mod_cast hbi
            exact mul_le_mul_of_nonneg_right hbi_int (by positivity)
      _ = ∑ i : Fin n, ((badAt i).card : ℤ) * (4 * (a : ℤ) ^ 2 * (m : ℤ)) := Finset.sum_mul _ _ _
      _ ≤ ∑ _i : Fin n, N * (b : ℤ) ^ 2 := Finset.sum_le_sum fun i _ => hbad_coord i
      _ = (n : ℤ) * (N * (b : ℤ) ^ 2) := by simp
  have hm_int : (n : ℤ) * (b : ℤ) ^ 2 ≤ 2 * (m : ℤ) * (a : ℤ) ^ 2 := by
    rw [hm_eq]; exact_mod_cast hm
  have hbadAll_half : 2 * (badAll.card : ℤ) ≤ N := by
    have hN0 : 0 ≤ N := by positivity
    have h1 : (badAll.card : ℤ) * (4 * (a : ℤ) ^ 2 * (m : ℤ)) ≤
        N * (2 * (m : ℤ) * (a : ℤ) ^ 2) := by nlinarith
    have hpos : (0 : ℤ) < 2 * (a : ℤ) ^ 2 * (m : ℤ) := by positivity
    have hmul : (2 * (badAll.card : ℤ)) * (2 * (a : ℤ) ^ 2 * (m : ℤ)) ≤
        N * (2 * (a : ℤ) ^ 2 * (m : ℤ)) := by linarith
    exact le_of_mul_le_mul_right hmul hpos
  let good := Finset.univ.filter fun V : Fin l → Fin n → Bool =>
    ∃ σ : Fin l → Bool, glRecoverVec P V σ = x
  have hcompl : Finset.univ \ badAll ⊆ good := by
    intro V hV
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, badAll, Finset.mem_biUnion,
      not_exists] at hV
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨σTrue V, funext fun i => ?_⟩
    have hnot : V ∉ badAt i := hV i
    simp only [badAt, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    exact hnot
  have hcard_good : Fintype.card (Fin l → Fin n → Bool) - badAll.card ≤ good.card := by
    have h1 := Finset.card_le_card hcompl
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at h1
    exact h1
  have hbad_nat : 2 * badAll.card ≤ Fintype.card (Fin l → Fin n → Bool) := by
    dsimp only [N] at hbadAll_half
    exact_mod_cast hbadAll_half
  dsimp only [good] at hcard_good
  omega

end RackoffRecovery

section CircuitHardcoreBit

/-- Concatenate a `k`-bit vector `y` and an `n`-bit vector `r` into a `(k + n)`-bit vector. -/
def concatVec {k n : ℕ} (y : Fin k → Bool) (r : Fin n → Bool) : Fin (k + n) → Bool :=
  fun j => if h : j.1 < k then y ⟨j.1, h⟩ else r ⟨j.1 - k, by omega⟩

/-- Hardwire the second input block `r : Fin n → Bool` (wires `k .. k + n - 1`) into a
`CircuitGate`, leaving wires `0 .. k - 1` as inputs `y : Fin k → Bool`. -/
def substSecondGate {k n : ℕ} (r : Fin n → Bool) : CircuitGate → CircuitGate
  | .const b => .const b
  | .input i =>
      if i < k then .input i
      else if h : i - k < n then .const (r ⟨i - k, h⟩)
      else .const false
  | .not a => .not a
  | .and a b => .and a b
  | .or a b => .or a b

lemma circuitValuesAux_substSecond {k n : ℕ} (y : Fin k → Bool) (r : Fin n → Bool)
    (acc : List Bool) (gs : List CircuitGate) :
    circuitValuesAux y acc (gs.map (substSecondGate (k := k) r)) =
      circuitValuesAux (concatVec y r) acc gs := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, circuitValuesAux]
      have hone : circuitEvalOne y acc (substSecondGate (k := k) r g) =
          circuitEvalOne (concatVec y r) acc g := by
        cases g with
        | const b => rfl
        | input i =>
            unfold substSecondGate circuitEvalOne concatVec
            by_cases h1 : i < k
            · have hkn : i < k + n := by omega
              simp [h1, hkn]
            · by_cases h2 : i - k < n
              · have hkn : i < k + n := by omega
                simp [h1, h2, hkn]
              · have hkn : ¬(i < k + n) := by omega
                simp [h1, h2, hkn]
        | not a => rfl
        | and a b => rfl
        | or a b => rfl
      rw [hone]
      exact ih _

lemma circuitEvalAt_substSecond {k n : ℕ} (y : Fin k → Bool) (r : Fin n → Bool)
    (gs : List CircuitGate) (out : ℕ) :
    circuitEvalAt y (gs.map (substSecondGate (k := k) r)) out =
      circuitEvalAt (concatVec y r) gs out := by
  unfold circuitEvalAt circuitValues
  rw [circuitValuesAux_substSecond]

/-- Build an explicit straight-line `CircuitGate` circuit on `k` inputs `y : Fin k → Bool` that
computes `glRecoverBit (fun r => circuitEvalAt (concatVec y r) gs out) V σ i`, reusing
`parallelCircuits` and `buildThreshold` from `BPPSubsetInPPoly.lean`. -/
theorem glRecoverBit_circuit_exists {k n l s : ℕ} (hl : 0 < l)
    (gs : List CircuitGate) (out : ℕ) (hout : out < gs.length) (hsize : gs.length ≤ s)
    (V : Fin l → Fin n → Bool) (σ : Fin l → Bool) (i : Fin n) :
    ∃ cgs : List CircuitGate, ∃ cout : ℕ,
      cout < cgs.length ∧
      cgs.length ≤ (2 ^ l - 1) * (s + 1) + (2 ^ l - 1) ^ 2 + (2 ^ l - 1) + 2 ∧
      ∀ y : Fin k → Bool,
        circuitEvalAt y cgs cout =
          glRecoverBit (fun r => circuitEvalAt (concatVec y r) gs out) V σ i := by
  let nonEmpty := nonEmptySubsets l
  let m : ℕ := nonEmpty.card
  have hm_eq : m = 2 ^ l - 1 := card_nonEmptySubsets l
  have h2l : 2 ≤ 2 ^ l := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hl
    simpa using this
  have hm_odd : m % 2 = 1 := by
    rw [hm_eq]
    have heven : 2 ∣ 2 ^ l := dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp hl)
    obtain ⟨q, hq⟩ := heven
    omega
  -- Enumerate the `m` nonempty subsets of `Fin l`.
  let enum : Fin m ≃ { S // S ∈ nonEmpty } := (Fintype.equivFinOfCardEq (by simp [m])).symm
  -- For each nonempty subset `S`, hardwire `r_S ⊕ e_i` and XOR with constant `subsetXorBit σ S`.
  let branch : Fin m → List CircuitGate × ℕ := fun idx =>
    let S := (enum idx).1
    let rVec := vecXor (subsetXorVec V S) (basisVec i)
    let subGs := gs.map (substSecondGate (k := k) rVec)
    if subsetXorBit σ S then
      (subGs ++ [.not out], subGs.length)
    else
      (subGs, out)
  have hbranch_out : ∀ idx : Fin m, (branch idx).2 < (branch idx).1.length := by
    intro idx
    dsimp only [branch]
    split_ifs <;> simp [hout]
  have hbranch_len : ∀ idx : Fin m, (branch idx).1.length ≤ s + 1 := by
    intro idx
    dsimp only [branch]
    split_ifs <;> simp <;> omega
  have hbranch_eval : ∀ (y : Fin k → Bool) (idx : Fin m),
      circuitEvalAt y (branch idx).1 (branch idx).2 =
        xor (circuitEvalAt (concatVec y (vecXor (subsetXorVec V (enum idx).1) (basisVec i)))
          gs out) (subsetXorBit σ (enum idx).1) := by
    intro y idx
    dsimp only [branch]
    cases hbit : subsetXorBit σ (enum idx).1
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
      exact circuitEvalAt_substSecond y _ gs out
    · simp only [↓reduceIte, Bool.xor_true]
      rw [circuitEvalAt_snoc_last]
      exact congrArg (!·) (circuitEvalAt_substSecond y _ gs out)
  let par := parallelCircuits m branch
  let thresh : ℕ := (m + 1) / 2
  let thr := buildThreshold par.1 thresh m par.2
  refine ⟨thr.1, thr.2 thresh, buildThreshold_wire_lt par.1 thresh m par.2 thresh le_rfl, ?_, ?_⟩
  · obtain ⟨extra, heq, hextra⟩ := buildThreshold_eq_append par.1 thresh m par.2
    have hpar_len : par.1.length ≤ m * (s + 1) :=
      parallelCircuits_length m branch (s + 1) hbranch_len
    change thr.1.length ≤ (2 ^ l - 1) * (s + 1) + (2 ^ l - 1) ^ 2 + (2 ^ l - 1) + 2
    dsimp only [thr]
    rw [heq, List.length_append, hextra]
    have h2th : 2 * thresh = m + 1 := by dsimp only [thresh]; omega
    have hmul : 2 * m * thresh = m ^ 2 + m := by
      calc 2 * m * thresh = m * (2 * thresh) := by ring
        _ = m * (m + 1) := by rw [h2th]
        _ = m ^ 2 + m := by ring
    rw [hmul, ← hm_eq]
    omega
  · intro y
    have hws : ∀ idx : Fin m, par.2 idx < par.1.length :=
      parallelCircuits_wire_lt m branch hbranch_out
    have heval := buildThreshold_eval y par.1 thresh m par.2 hws thresh le_rfl
    change circuitEvalAt y thr.1 (thr.2 thresh) = _
    dsimp only [thr]
    rw [heval]
    unfold glRecoverBit
    have hcard_eq :
        (Finset.univ.filter fun idx : Fin m => circuitEvalAt y par.1 (par.2 idx) = true).card =
          (nonEmpty.filter fun S =>
            xor (circuitEvalAt (concatVec y (vecXor (subsetXorVec V S) (basisVec i))) gs out)
              (subsetXorBit σ S) = true).card := by
      refine Finset.card_bij (fun idx _ => (enum idx).1) ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        rw [parallelCircuits_eval y m branch hbranch_out idx, hbranch_eval y idx] at hidx
        exact Finset.mem_filter.mpr ⟨(enum idx).2, hidx⟩
      · intro idx₁ _ idx₂ _ heq
        exact enum.injective (Subtype.ext heq)
      · intro S hS
        obtain ⟨hSmem, hSval⟩ := Finset.mem_filter.mp hS
        refine ⟨enum.symm ⟨S, hSmem⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [parallelCircuits_eval y m branch hbranch_out, hbranch_eval]
        simpa using hSval
    change decide (thresh ≤ _) = decide (m ≤ 2 * _)
    rw [hcard_eq]
    have hiff : thresh ≤ (nonEmpty.filter fun S =>
        xor (circuitEvalAt (concatVec y (vecXor (subsetXorVec V S) (basisVec i))) gs out)
          (subsetXorBit σ S) = true).card ↔
        m ≤ 2 * (nonEmpty.filter fun S =>
          xor (circuitEvalAt (concatVec y (vecXor (subsetXorVec V S) (basisVec i))) gs out)
            (subsetXorBit σ S) = true).card := by
      dsimp only [thresh]; omega
    exact decide_eq_decide.mpr hiff

/-- **Non-Uniform Goldreich–Levin Hardcore Predicate Theorem (`CircuitGate` Form)**:
Let `f : (Fin n → Bool) → (Fin k → Bool)` be any function and let `(gs, out)` be a straight-line
`CircuitGate` circuit of size `≤ s` taking `(f x, r)` that predicts `⟨x, r⟩` with overall advantage
at least `ε = a / b` over uniform `(x, r) ∈ {0, 1}ⁿ × {0, 1}ⁿ`.
Then for any `l ≥ 1` with `n * (2 * b)² ≤ 2 * (2ˡ - 1) * a²`, there exists an explicit `n`-output
`CircuitGate` inverter `inv : Fin n → List CircuitGate × ℕ` (each output bit having size at most
`(2ˡ - 1) * (s + 1) + (2ˡ - 1)² + (2ˡ - 1) + 2`) that recovers `x` (and hence satisfies
`f (inv (f x)) = f x`) on at least an `a / (2 * b * 2ˡ)` fraction of all `x ∈ {0, 1}ⁿ`. -/
theorem goldreichLevin_circuit_inverter {k n l s a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (f : (Fin n → Bool) → (Fin k → Bool))
    (gs : List CircuitGate) (out : ℕ) (hout : out < gs.length) (hsize : gs.length ≤ s)
    (hadv : (b + 2 * a) * (2 ^ n * 2 ^ n) ≤
      2 * b * (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
        circuitEvalAt (concatVec (f p.1) p.2) gs out = innerProdBool p.1 p.2).card)
    (hm : n * (2 * b) ^ 2 ≤ 2 * (2 ^ l - 1) * a ^ 2) :
    ∃ inv : Fin n → List CircuitGate × ℕ,
      (∀ i, (inv i).2 < (inv i).1.length) ∧
      (∀ i, (inv i).1.length ≤ (2 ^ l - 1) * (s + 1) + (2 ^ l - 1) ^ 2 + (2 ^ l - 1) + 2) ∧
      a * 2 ^ n ≤
        2 * b * 2 ^ l * (Finset.univ.filter fun x : Fin n → Bool =>
          (fun i => circuitEvalAt (f x) (inv i).1 (inv i).2) = x).card ∧
      a * 2 ^ n ≤
        2 * b * 2 ^ l * (Finset.univ.filter fun x : Fin n → Bool =>
          f (fun i => circuitEvalAt (f x) (inv i).1 (inv i).2) = f x).card := by
  let P : (Fin k → Bool) → (Fin n → Bool) → Bool := fun y r =>
    circuitEvalAt (concatVec y r) gs out
  let goodR : (Fin n → Bool) → ℕ := fun x =>
    (Finset.univ.filter fun r : Fin n → Bool => P (f x) r = innerProdBool x r).card
  -- Step 1 (Markov averaging over `x`): at least an `a / b` fraction of `x` have advantage ≥ `a / (2b)`.
  let goodX := Finset.univ.filter fun x : Fin n → Bool =>
    (2 * b + 2 * a) * 2 ^ n ≤ 2 * (2 * b) * goodR x
  have hsum_goodR :
      ∑ x : Fin n → Bool, goodR x =
        (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
          P (f p.1) p.2 = innerProdBool p.1 p.2).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    simp only [goodR, Finset.card_filter]
  have hgoodX_card : a * 2 ^ n ≤ b * goodX.card := by
    have hsplit :
        2 * (2 * b) * ∑ x : Fin n → Bool, goodR x ≤
          2 * (2 * b) * (goodX.card * 2 ^ n) +
            (2 ^ n - goodX.card) * ((2 * b + 2 * a) * 2 ^ n) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : Fin n → Bool => (2 * b + 2 * a) * 2 ^ n ≤ 2 * (2 * b) * goodR x), mul_add]
      have h1 : 2 * (2 * b) * ∑ x ∈ goodX, goodR x ≤ 2 * (2 * b) * (goodX.card * 2 ^ n) := by
        apply Nat.mul_le_mul_left
        calc ∑ x ∈ goodX, goodR x
            ≤ ∑ _x ∈ goodX, 2 ^ n := Finset.sum_le_sum fun x _ => by
                have := Finset.card_le_univ
                  (Finset.univ.filter fun r : Fin n → Bool => P (f x) r = innerProdBool x r)
                simpa using this
          _ = goodX.card * 2 ^ n := by simp
      have h2 :
          2 * (2 * b) * ∑ x ∈ Finset.univ.filter
              (fun x : Fin n → Bool => ¬(2 * b + 2 * a) * 2 ^ n ≤ 2 * (2 * b) * goodR x),
              goodR x ≤
            (2 ^ n - goodX.card) * ((2 * b + 2 * a) * 2 ^ n) := by
        rw [Finset.mul_sum]
        calc ∑ x ∈ Finset.univ.filter
                (fun x : Fin n → Bool => ¬(2 * b + 2 * a) * 2 ^ n ≤ 2 * (2 * b) * goodR x),
                2 * (2 * b) * goodR x
            ≤ ∑ _x ∈ Finset.univ.filter
                (fun x : Fin n → Bool => ¬(2 * b + 2 * a) * 2 ^ n ≤ 2 * (2 * b) * goodR x),
                (2 * b + 2 * a) * 2 ^ n := by
                  apply Finset.sum_le_sum
                  intro x hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
                  exact le_of_lt hx
          _ = (Finset.univ.filter
                (fun x : Fin n → Bool => ¬(2 * b + 2 * a) * 2 ^ n ≤ 2 * (2 * b) * goodR x)).card *
                ((2 * b + 2 * a) * 2 ^ n) := by simp
          _ = (2 ^ n - goodX.card) * ((2 * b + 2 * a) * 2 ^ n) := by
                congr 1
                have hdisj : Disjoint goodX
                    (Finset.univ.filter fun x : Fin n → Bool =>
                      ¬(2 * b + 2 * a) * 2 ^ n ≤ 2 * (2 * b) * goodR x) := by
                  rw [Finset.disjoint_filter]
                  intro x _ h1 h2; exact h2 h1
                have hunion : goodX ∪
                    (Finset.univ.filter fun x : Fin n → Bool =>
                      ¬(2 * b + 2 * a) * 2 ^ n ≤ 2 * (2 * b) * goodR x) = Finset.univ := by
                  ext x
                  simp only [goodX, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                    iff_true]
                  exact em _
                have htot := Finset.card_union_of_disjoint hdisj
                rw [hunion, Finset.card_univ] at htot
                have hcard2n : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
                omega
      exact Nat.add_le_add h1 h2
    rw [hsum_goodR] at hsplit
    have hle_goodX : goodX.card ≤ 2 ^ n := by
      have := Finset.card_le_univ goodX
      simpa using this
    have hpos2n : (0 : ℤ) < (2 ^ n : ℤ) := by positivity
    have hsplit_int :
        2 * (2 * (b : ℤ)) *
          ((Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
            P (f p.1) p.2 = innerProdBool p.1 p.2).card : ℤ) ≤
          2 * (2 * (b : ℤ)) * ((goodX.card : ℤ) * (2 ^ n : ℤ)) +
            ((2 ^ n : ℤ) - (goodX.card : ℤ)) * ((2 * (b : ℤ) + 2 * (a : ℤ)) * (2 ^ n : ℤ)) := by
      have hcast : ((2 ^ n - goodX.card : ℕ) : ℤ) = (2 ^ n : ℤ) - (goodX.card : ℤ) := by
        rw [Nat.cast_sub hle_goodX]; push_cast; rfl
      have hsplit_z :
          (2 * (2 * (b : ℤ))) *
            ((Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
              P (f p.1) p.2 = innerProdBool p.1 p.2).card : ℤ) ≤
            (2 * (2 * (b : ℤ))) * ((goodX.card : ℤ) * (2 ^ n : ℤ)) +
              ((2 ^ n - goodX.card : ℕ) : ℤ) * ((2 * (b : ℤ) + 2 * (a : ℤ)) * (2 ^ n : ℤ)) := by
        exact_mod_cast hsplit
      rwa [hcast] at hsplit_z
    have hadv_int : ((b : ℤ) + 2 * (a : ℤ)) * ((2 ^ n : ℤ) * (2 ^ n : ℤ)) ≤
        2 * (b : ℤ) *
          ((Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
            P (f p.1) p.2 = innerProdBool p.1 p.2).card : ℤ) := by
      exact_mod_cast hadv
    have hdiff_int : 2 * (a : ℤ) * (2 ^ n : ℤ) * (2 ^ n : ℤ) ≤
        2 * ((b : ℤ) - (a : ℤ)) * (goodX.card : ℤ) * (2 ^ n : ℤ) := by
      linarith
    have ha_good : (0 : ℤ) ≤ 2 * (a : ℤ) * (goodX.card : ℤ) * (2 ^ n : ℤ) := by positivity
    have hbound_int : 2 * (a : ℤ) * (2 ^ n : ℤ) * (2 ^ n : ℤ) ≤
        2 * (b : ℤ) * (goodX.card : ℤ) * (2 ^ n : ℤ) := by linarith
    have hcancel : (a : ℤ) * (2 ^ n : ℤ) ≤ (b : ℤ) * (goodX.card : ℤ) := by
      have hmul : ((a : ℤ) * (2 ^ n : ℤ)) * (2 * (2 ^ n : ℤ)) ≤
          ((b : ℤ) * (goodX.card : ℤ)) * (2 * (2 ^ n : ℤ)) := by linarith
      exact le_of_mul_le_mul_right hmul (by positivity)
    exact_mod_cast hcancel
  -- Step 2 (Averaging over `(V, σ)`): by `goldreichLevin_list_decode`, there exists `(V₀, σ₀)`
  -- recovering at least an `a / (2 * b * 2ˡ)` fraction of all `x`.
  let hits : (Fin l → Fin n → Bool) × (Fin l → Bool) → ℕ := fun p =>
    (Finset.univ.filter fun x : Fin n → Bool => glRecoverVec (P (f x)) p.1 p.2 = x).card
  have hsum_hits :
      goodX.card * Fintype.card (Fin l → Fin n → Bool) ≤
        2 * ∑ p : (Fin l → Fin n → Bool) × (Fin l → Bool), hits p := by
    have hperX : ∀ x ∈ goodX,
        Fintype.card (Fin l → Fin n → Bool) ≤
          2 * (Finset.univ.filter fun p : (Fin l → Fin n → Bool) × (Fin l → Bool) =>
            glRecoverVec (P (f x)) p.1 p.2 = x).card := by
      intro x hx
      simp only [goodX, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hld := goldreichLevin_list_decode (l := l) (n := n) (a := a) (b := 2 * b)
        ha (by omega) hl (P (f x)) x hx hm
      have hle_pairs :
          (Finset.univ.filter fun V : Fin l → Fin n → Bool =>
            ∃ σ : Fin l → Bool, glRecoverVec (P (f x)) V σ = x).card ≤
          (Finset.univ.filter fun p : (Fin l → Fin n → Bool) × (Fin l → Bool) =>
            glRecoverVec (P (f x)) p.1 p.2 = x).card := by
        let fV := Finset.univ.filter fun V : Fin l → Fin n → Bool =>
          ∃ σ : Fin l → Bool, glRecoverVec (P (f x)) V σ = x
        let fP := Finset.univ.filter fun p : (Fin l → Fin n → Bool) × (Fin l → Bool) =>
          glRecoverVec (P (f x)) p.1 p.2 = x
        have hsub : fV ⊆ fP.image Prod.fst := by
          intro V hV
          obtain ⟨σ, hσ⟩ := (Finset.mem_filter.mp hV).2
          exact Finset.mem_image.mpr ⟨(V, σ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩, rfl⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      omega
    have hswap :
        ∑ p : (Fin l → Fin n → Bool) × (Fin l → Bool), hits p =
          ∑ x : Fin n → Bool,
            (Finset.univ.filter fun p : (Fin l → Fin n → Bool) × (Fin l → Bool) =>
              glRecoverVec (P (f x)) p.1 p.2 = x).card := by
      simp only [hits, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc goodX.card * Fintype.card (Fin l → Fin n → Bool)
        = ∑ _x ∈ goodX, Fintype.card (Fin l → Fin n → Bool) := by simp
      _ ≤ ∑ x ∈ goodX, 2 *
            (Finset.univ.filter fun p : (Fin l → Fin n → Bool) × (Fin l → Bool) =>
              glRecoverVec (P (f x)) p.1 p.2 = x).card := Finset.sum_le_sum hperX
      _ = 2 * ∑ x ∈ goodX,
            (Finset.univ.filter fun p : (Fin l → Fin n → Bool) × (Fin l → Bool) =>
              glRecoverVec (P (f x)) p.1 p.2 = x).card := by rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ x : Fin n → Bool,
            (Finset.univ.filter fun p : (Fin l → Fin n → Bool) × (Fin l → Bool) =>
              glRecoverVec (P (f x)) p.1 p.2 = x).card :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  -- Pigeonhole: pick `(V₀, σ₀)` maximizing `hits`.
  have hex_pair : ∃ p₀ : (Fin l → Fin n → Bool) × (Fin l → Bool),
      a * 2 ^ n ≤ 2 * b * 2 ^ l * hits p₀ := by
    by_contra hno
    push Not at hno
    have hsum_lt :
        2 * b * 2 ^ l * ∑ p : (Fin l → Fin n → Bool) × (Fin l → Bool), hits p <
          Fintype.card ((Fin l → Fin n → Bool) × (Fin l → Bool)) * (a * 2 ^ n) := by
      rw [Finset.mul_sum]
      have hne : (Finset.univ : Finset ((Fin l → Fin n → Bool) × (Fin l → Bool))).Nonempty :=
        Finset.univ_nonempty
      calc ∑ p : (Fin l → Fin n → Bool) × (Fin l → Bool), 2 * b * 2 ^ l * hits p
          < ∑ _p : (Fin l → Fin n → Bool) × (Fin l → Bool), a * 2 ^ n :=
            Finset.sum_lt_sum_of_nonempty hne fun p _ => hno p
        _ = Fintype.card ((Fin l → Fin n → Bool) × (Fin l → Bool)) * (a * 2 ^ n) := by simp
    have hcard_prod :
        Fintype.card ((Fin l → Fin n → Bool) × (Fin l → Bool)) =
          Fintype.card (Fin l → Fin n → Bool) * 2 ^ l := by
      simp [Fintype.card_prod]
    rw [hcard_prod] at hsum_lt
    have hcomb1 :
        a * 2 ^ n * Fintype.card (Fin l → Fin n → Bool) ≤
          2 * b * ∑ p : (Fin l → Fin n → Bool) × (Fin l → Bool), hits p := by
      calc a * 2 ^ n * Fintype.card (Fin l → Fin n → Bool)
          ≤ b * goodX.card * Fintype.card (Fin l → Fin n → Bool) :=
            Nat.mul_le_mul_right _ hgoodX_card
        _ = b * (goodX.card * Fintype.card (Fin l → Fin n → Bool)) := by ring
        _ ≤ b * (2 * ∑ p, hits p) := Nat.mul_le_mul_left b hsum_hits
        _ = 2 * b * ∑ p, hits p := by ring
    have hcomb2 := Nat.mul_le_mul_right (2 ^ l) hcomb1
    have hEq1 :
        a * 2 ^ n * Fintype.card (Fin l → Fin n → Bool) * 2 ^ l =
          Fintype.card (Fin l → Fin n → Bool) * 2 ^ l * (a * 2 ^ n) := by ring
    have hEq2 :
        2 * b * (∑ p, hits p) * 2 ^ l = 2 * b * 2 ^ l * ∑ p, hits p := by ring
    omega
  obtain ⟨⟨V₀, σ₀⟩, hhits₀⟩ := hex_pair
  -- Step 3: Compile each coordinate `i : Fin n` of `glRecoverVec (P ·) V₀ σ₀` into a `CircuitGate`.
  have hcomp : ∀ i : Fin n,
      ∃ cgs : List CircuitGate, ∃ cout : ℕ,
        cout < cgs.length ∧
        cgs.length ≤ (2 ^ l - 1) * (s + 1) + (2 ^ l - 1) ^ 2 + (2 ^ l - 1) + 2 ∧
        ∀ y : Fin k → Bool, circuitEvalAt y cgs cout = glRecoverBit (P y) V₀ σ₀ i :=
    fun i => glRecoverBit_circuit_exists hl gs out hout hsize V₀ σ₀ i
  choose cgs cout hcout hclen hceval using hcomp
  refine ⟨fun i => (cgs i, cout i), hcout, hclen, ?_, ?_⟩
  · have hfilt :
        (Finset.univ.filter fun x : Fin n → Bool =>
          (fun i => circuitEvalAt (f x) (cgs i) (cout i)) = x) =
        (Finset.univ.filter fun x : Fin n → Bool => glRecoverVec (P (f x)) V₀ σ₀ = x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfn : (fun i => circuitEvalAt (f x) (cgs i) (cout i)) = glRecoverVec (P (f x)) V₀ σ₀ :=
        funext fun i => hceval i (f x)
      rw [hfn]
    rw [hfilt]
    exact hhits₀
  · have hsub :
        (Finset.univ.filter fun x : Fin n → Bool => glRecoverVec (P (f x)) V₀ σ₀ = x) ⊆
        (Finset.univ.filter fun x : Fin n → Bool =>
          f (fun i => circuitEvalAt (f x) (cgs i) (cout i)) = f x) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hfn : (fun i => circuitEvalAt (f x) (cgs i) (cout i)) = glRecoverVec (P (f x)) V₀ σ₀ :=
        funext fun i => hceval i (f x)
      rw [hfn, hx]
    exact le_trans hhits₀ (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

end CircuitHardcoreBit

end ComplexityTheory
