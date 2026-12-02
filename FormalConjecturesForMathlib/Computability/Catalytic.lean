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

public import FormalConjecturesForMathlib.Computability.Circuit

/-!
# Clean Affine 3-Register Catalytic Simulation of Boolean Formulas

This file formalizes the core algebraic engine of catalytic computing (Ben-Or–Cleve 1992;
Buhrman–Cleve–Koucký–Loff–Speelman, STOC 2014) over $\mathbb{F}_2$ in two layers:

1. **Linear $\mathrm{SL}_3(\mathbb{F}_2)$ compiler (`compileCatalyticMul`, Ben-Or–Cleve Theorem 1):**
   Using only the two linear register-XOR shear instructions (`xorReg` and `xorInputReg`, which
   lie in $\mathrm{SL}_3(\mathbb{F}_2)$ and therefore fix the all-zero state), every fan-in-2
   Boolean formula `φ` of depth `d` compiles to a reversible program cleanly XORing
   `(φ.eval inp) && r b` into register `a` while restoring the other two registers via the
   $\mathrm{SL}_3(\mathbb{F}_2)$ commutator (`execCatalytic_commutator`).
2. **Affine clean simulation (`exists_clean_catalytic_program`, Buhrman et al. §3):**
   Applying the linear compiler twice and toggling the source register (`toggle 1`, an affine
   instruction that adds a constant `1`) between the two applications cancels the source
   register's initial value. This yields a reversible straight-line program `P` of length at
   most `6 * 4 ^ d` on **3 dirty catalytic registers** `r : Fin 3 → Bool` that, for *every*
   initial dirty state `r`, XORs `φ.eval inp` into register `0` while restoring registers `1`
   and `2` identically. Because `toggle` adds a constant (for instance, on `.const true` the
   program sends `(0, 0, 0)` to `(1, 0, 0)`, whereas every element of $\mathrm{SL}_3(\mathbb{F}_2)$
   fixes zero), the resulting clean simulation is **affine**, matching the skew instruction
   model of Buhrman et al. where adding a constant is allowed.

Every elementary instruction is an involution (`CatalyticInstr.exec_involutive`). We also include:
* `BoolFormula.exists_circuit`: compilation from `BoolFormula` to `ComplexityTheory.CircuitGate`.
* `commuting_involutions_commutator_eq_id`: the elementary contrast showing that *commuting*
  involutions have trivial commutators (so non-commutativity in $\mathrm{SL}_3(\mathbb{F}_2)$
  is essential for reversible catalytic `AND`).

## Main definitions

* `ComplexityTheory.BoolFormula`: fan-in-2 Boolean formulas with `depth` and `eval`.
* `ComplexityTheory.CatalyticInstr`: involutive elementary instructions on 3 `Bool` registers
  (linear $\mathrm{SL}_3(\mathbb{F}_2)$ shears `xorReg`, `xorInputReg`, plus the affine constant
  addition `toggle`).
* `ComplexityTheory.execCatalytic`: sequential execution of a catalytic register program.
* `ComplexityTheory.compileCatalyticMul`: linear $\mathrm{SL}_3(\mathbb{F}_2)$ compiler
  (Ben-Or–Cleve Theorem 1) adding `(φ.eval inp) && r b` into register `a`.

## Main theorems

* `ComplexityTheory.CatalyticInstr.exec_involutive`: every elementary instruction is an involution.
* `ComplexityTheory.execCatalytic_reverse`: reversing a program inverts it.
* `ComplexityTheory.execCatalytic_commutator`: the $\mathrm{SL}_3(\mathbb{F}_2)$ commutator
  `Q ++ P ++ Q ++ P` cleanly multiplies two linear catalytic additions.
* `ComplexityTheory.exists_clean_catalytic_program`: every depth-`d` Boolean formula has a clean
  affine 3-register catalytic program of length at most `6 * 4 ^ d` in the skew instruction model.
* `ComplexityTheory.BoolFormula.exists_circuit`: every `BoolFormula` compiles to `List CircuitGate`.
-/

@[expose] public section

namespace ComplexityTheory

/-! ### Fan-in-2 Boolean formulas -/

/-- Fan-in-2 Boolean formulas (tree-structured counterpart to `List CircuitGate`). -/
inductive BoolFormula
  | const (b : Bool)
  | input (i : ℕ)
  | not (φ : BoolFormula)
  | and (φ ψ : BoolFormula)
  | or (φ ψ : BoolFormula)

/-- Depth of a Boolean formula. -/
def BoolFormula.depth : BoolFormula → ℕ
  | .const _ | .input _ => 0
  | .not φ => φ.depth + 1
  | .and φ ψ | .or φ ψ => max φ.depth ψ.depth + 1

/-- Evaluate a Boolean formula against an `n`-bit input (out-of-range inputs read `false`,
matching `ComplexityTheory.circuitEvalOne`). -/
def BoolFormula.eval {n : ℕ} (inp : Fin n → Bool) : BoolFormula → Bool
  | .const b => b
  | .input i => if h : i < n then inp ⟨i, h⟩ else false
  | .not φ => !(φ.eval inp)
  | .and φ ψ => φ.eval inp && ψ.eval inp
  | .or φ ψ => φ.eval inp || ψ.eval inp

/-! ### Elementary involutive instructions on 3 catalytic registers -/

/--
Elementary reversible (involutive) instructions on 3 catalytic `Bool` registers.
`xorReg` and `xorInputReg` are linear shears in $\mathrm{SL}_3(\mathbb{F}_2)$ (they fix the
all-zero register state), whereas `toggle` adds the constant `1` to a register (an affine
involution matching the skew instruction model of Buhrman et al., §3).
-/
inductive CatalyticInstr
  | toggle (dst : Fin 3)
  | xorReg (dst src : Fin 3) (h : dst ≠ src)
  | xorInputReg (dst src : Fin 3) (h : dst ≠ src) (var : ℕ)

/-- Execute a single reversible instruction on register state `r : Fin 3 → Bool`. -/
def CatalyticInstr.exec {n : ℕ} (inp : Fin n → Bool) (r : Fin 3 → Bool) :
    CatalyticInstr → (Fin 3 → Bool)
  | .toggle dst => Function.update r dst (!r dst)
  | .xorReg dst src _ => Function.update r dst (xor (r dst) (r src))
  | .xorInputReg dst src _ i =>
      let b := if h : i < n then inp ⟨i, h⟩ else false
      Function.update r dst (xor (r dst) (b && r src))

/-- Execute a straight-line catalytic register program from left to right. -/
def execCatalytic {n : ℕ} (inp : Fin n → Bool) (r : Fin 3 → Bool)
    (P : List CatalyticInstr) : Fin 3 → Bool :=
  P.foldl (CatalyticInstr.exec inp) r

@[simp]
theorem execCatalytic_nil {n : ℕ} (inp : Fin n → Bool) (r : Fin 3 → Bool) :
    execCatalytic inp r [] = r := rfl

@[simp]
theorem execCatalytic_cons {n : ℕ} (inp : Fin n → Bool) (r : Fin 3 → Bool)
    (inst : CatalyticInstr) (P : List CatalyticInstr) :
    execCatalytic inp r (inst :: P) = execCatalytic inp (inst.exec inp r) P := rfl

@[simp]
theorem execCatalytic_append {n : ℕ} (inp : Fin n → Bool) (r : Fin 3 → Bool)
    (P Q : List CatalyticInstr) :
    execCatalytic inp r (P ++ Q) = execCatalytic inp (execCatalytic inp r P) Q :=
  List.foldl_append

/-- Every elementary catalytic instruction is an involution. -/
theorem CatalyticInstr.exec_involutive {n : ℕ} (inp : Fin n → Bool)
    (r : Fin 3 → Bool) (instr : CatalyticInstr) :
    instr.exec inp (instr.exec inp r) = r := by
  cases instr with
  | toggle dst =>
    funext k
    by_cases hk : k = dst
    · subst hk
      simp [CatalyticInstr.exec, Function.update]
    · simp [CatalyticInstr.exec, Function.update, hk]
  | xorReg dst src h =>
    funext k
    by_cases hk : k = dst
    · subst hk
      simp only [CatalyticInstr.exec, Function.update_self, Function.update_of_ne h.symm]
      cases r k <;> cases r src <;> rfl
    · simp [CatalyticInstr.exec, Function.update, hk]
  | xorInputReg dst src h i =>
    funext k
    by_cases hk : k = dst
    · subst hk
      simp only [CatalyticInstr.exec, Function.update_self, Function.update_of_ne h.symm]
      cases (if hi : i < n then inp ⟨i, hi⟩ else false) <;> cases r k <;> cases r src <;> rfl
    · simp [CatalyticInstr.exec, Function.update, hk]

/-- Reversing any catalytic register program inverts its action on every register state. -/
theorem execCatalytic_reverse {n : ℕ} (inp : Fin n → Bool)
    (r : Fin 3 → Bool) (P : List CatalyticInstr) :
    execCatalytic inp (execCatalytic inp r P) P.reverse = r := by
  induction P generalizing r with
  | nil => rfl
  | cons inst rest ih =>
    simp only [List.reverse_cons, execCatalytic_cons, execCatalytic_append, execCatalytic_nil]
    rw [ih (inst.exec inp r), CatalyticInstr.exec_involutive]

/-- Contrast: any two *commuting* involutions have trivial commutator `f ∘ g ∘ f ∘ g = id`. -/
theorem commuting_involutions_commutator_eq_id {α : Type*} {f g : α → α}
    (hf : Function.Involutive f) (hg : Function.Involutive g)
    (hcomm : ∀ x, f (g x) = g (f x)) :
    ∀ x, f (g (f (g x))) = x := by
  intro x
  rw [hcomm x, hg (f x), hf x]

/-! ### Linear $\mathrm{SL}_3(\mathbb{F}_2)$ commutator compiler and affine clean simulation -/

/--
**Core Commutator Lemma ($\mathrm{SL}_3(\mathbb{F}_2)$):**
For distinct registers `a, b, c : Fin 3`, if `P` cleanly XORs `f && r c` into `r a`
and `Q` cleanly XORs `g && r b` into `r c`, then `Q ++ P ++ Q ++ P` cleanly XORs
`(f && g) && r b` into `r a` while restoring `r b` and `r c` identically.
-/
theorem execCatalytic_commutator {n : ℕ} (inp : Fin n → Bool)
    (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (P Q : List CatalyticInstr) (f g : Bool)
    (hP : ∀ r : Fin 3 → Bool,
      execCatalytic inp r P = Function.update r a (xor (r a) (f && r c)))
    (hQ : ∀ r : Fin 3 → Bool,
      execCatalytic inp r Q = Function.update r c (xor (r c) (g && r b))) :
    ∀ r : Fin 3 → Bool,
      execCatalytic inp r (Q ++ P ++ Q ++ P) =
        Function.update r a (xor (r a) ((f && g) && r b)) := by
  intro r
  rw [execCatalytic_append, execCatalytic_append, execCatalytic_append, hQ, hP, hQ, hP]
  funext k
  by_cases hka : k = a
  · subst hka
    simp only [Function.update_self, Function.update_of_ne hac, Function.update_of_ne hac.symm,
      Function.update_of_ne hab.symm, Function.update_of_ne hbc]
    cases f <;> cases g <;> cases r k <;> cases r b <;> cases r c <;> rfl
  · by_cases hkc : k = c
    · subst hkc
      simp only [Function.update_of_ne hka, Function.update_self, Function.update_of_ne hab.symm,
        Function.update_of_ne hbc]
      cases f <;> cases g <;> cases r b <;> cases r k <;> rfl
    · simp only [Function.update_of_ne hka, Function.update_of_ne hkc]

/-- The unique third register in `Fin 3` distinct from `a` and `b`. -/
def thirdReg (a b : Fin 3) : Fin 3 :=
  ⟨(3 - (a.val + b.val) % 3) % 3, by omega⟩

theorem ne_thirdReg_left {a b : Fin 3} (hab : a ≠ b) : a ≠ thirdReg a b := by
  intro h
  have hv : a.val = (3 - (a.val + b.val) % 3) % 3 := congrArg Fin.val h
  have hne : a.val ≠ b.val := fun he => hab (Fin.ext he)
  omega

theorem ne_thirdReg_right {a b : Fin 3} (hab : a ≠ b) : b ≠ thirdReg a b := by
  intro h
  have hv : b.val = (3 - (a.val + b.val) % 3) % 3 := congrArg Fin.val h
  have hne : a.val ≠ b.val := fun he => hab (Fin.ext he)
  omega

/--
Linear $\mathrm{SL}_3(\mathbb{F}_2)$ compiler (Ben-Or–Cleve 1992, Theorem 1): compiles a Boolean
formula `φ` using only the linear shear instructions `xorReg` and `xorInputReg` (no `toggle`)
into a catalytic program cleanly XORing `(φ.eval inp) && r b` into register `a` while restoring
all other registers.
-/
def compileCatalyticMul : (φ : BoolFormula) → (a b : Fin 3) → a ≠ b → List CatalyticInstr
  | .const false, _, _, _ => []
  | .const true, a, b, hab => [.xorReg a b hab]
  | .input i, a, b, hab => [.xorInputReg a b hab i]
  | .not ψ, a, b, hab => compileCatalyticMul ψ a b hab ++ [.xorReg a b hab]
  | .and ψ₁ ψ₂, a, b, hab =>
      let c := thirdReg a b
      let P := compileCatalyticMul ψ₁ a c (ne_thirdReg_left hab)
      let Q := compileCatalyticMul ψ₂ c b (ne_thirdReg_right hab).symm
      Q ++ P ++ Q ++ P
  | .or ψ₁ ψ₂, a, b, hab =>
      let c := thirdReg a b
      let P := compileCatalyticMul ψ₁ a c (ne_thirdReg_left hab) ++
        [.xorReg a c (ne_thirdReg_left hab)]
      let Q := compileCatalyticMul ψ₂ c b (ne_thirdReg_right hab).symm ++
        [.xorReg c b (ne_thirdReg_right hab).symm]
      Q ++ P ++ Q ++ P ++ [.xorReg a b hab]

private theorem compileCatalyticMul_length (φ : BoolFormula) (a b : Fin 3) (hab : a ≠ b) :
    (compileCatalyticMul φ a b hab).length + 2 ≤ 3 * 4 ^ φ.depth := by
  induction φ generalizing a b with
  | const val =>
    cases val <;> simp [compileCatalyticMul, BoolFormula.depth]
  | input i =>
    simp [compileCatalyticMul, BoolFormula.depth]
  | not ψ ih =>
    have hψ := ih a b hab
    simp only [compileCatalyticMul, List.length_append, List.length_cons, List.length_nil,
      BoolFormula.depth, Nat.pow_succ]
    have hpos : 1 ≤ 4 ^ ψ.depth := Nat.one_le_pow _ _ (by omega)
    omega
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    have h1 := ih₁ a (thirdReg a b) (ne_thirdReg_left hab)
    have h2 := ih₂ (thirdReg a b) b (ne_thirdReg_right hab).symm
    have hp1 : 4 ^ ψ₁.depth ≤ 4 ^ max ψ₁.depth ψ₂.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : 4 ^ ψ₂.depth ≤ 4 ^ max ψ₁.depth ψ₂.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    simp only [compileCatalyticMul, List.length_append, BoolFormula.depth, Nat.pow_succ]
    omega
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    have h1 := ih₁ a (thirdReg a b) (ne_thirdReg_left hab)
    have h2 := ih₂ (thirdReg a b) b (ne_thirdReg_right hab).symm
    have hp1 : 4 ^ ψ₁.depth ≤ 4 ^ max ψ₁.depth ψ₂.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : 4 ^ ψ₂.depth ≤ 4 ^ max ψ₁.depth ψ₂.depth :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    simp only [compileCatalyticMul, List.length_append, List.length_cons, List.length_nil,
      BoolFormula.depth, Nat.pow_succ]
    omega

private theorem exec_xorReg_after_mul {n : ℕ} (inp : Fin n → Bool)
    (a b : Fin 3) (hab : a ≠ b) (P : List CatalyticInstr) (v : Bool)
    (hP : ∀ r : Fin 3 → Bool,
      execCatalytic inp r P = Function.update r a (xor (r a) (v && r b))) :
    ∀ r : Fin 3 → Bool,
      execCatalytic inp r (P ++ [.xorReg a b hab]) =
        Function.update r a (xor (r a) ((!v) && r b)) := by
  intro r
  rw [execCatalytic_append, hP, execCatalytic_cons, execCatalytic_nil]
  funext k
  by_cases hka : k = a
  · subst hka
    simp only [CatalyticInstr.exec, Function.update_self, Function.update_of_ne hab.symm]
    cases v <;> cases r k <;> cases r b <;> rfl
  · simp [CatalyticInstr.exec, Function.update, hka]

private theorem compileCatalyticMul_spec (φ : BoolFormula) (a b : Fin 3) (hab : a ≠ b) :
    ∀ {n : ℕ} (inp : Fin n → Bool) (r : Fin 3 → Bool),
      execCatalytic inp r (compileCatalyticMul φ a b hab) =
        Function.update r a (xor (r a) (φ.eval inp && r b)) := by
  induction φ generalizing a b with
  | const val =>
    intro n inp r
    cases val
    · funext k
      by_cases hka : k = a
      · subst hka
        simp [compileCatalyticMul, BoolFormula.eval, Function.update]
      · simp [compileCatalyticMul, Function.update, hka]
    · funext k
      by_cases hka : k = a
      · subst hka
        simp [compileCatalyticMul, BoolFormula.eval, CatalyticInstr.exec, Function.update]
      · simp [compileCatalyticMul, CatalyticInstr.exec, Function.update, hka]
  | input i =>
    intro n inp r
    rfl
  | not ψ ih =>
    intro n inp r
    exact exec_xorReg_after_mul inp a b hab _ (ψ.eval inp) (ih a b hab inp) r
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro n inp r
    simp only [compileCatalyticMul, BoolFormula.eval]
    exact execCatalytic_commutator inp a b (thirdReg a b) hab
      (ne_thirdReg_left hab) (ne_thirdReg_right hab) _ _
      (ψ₁.eval inp) (ψ₂.eval inp)
      (ih₁ a (thirdReg a b) (ne_thirdReg_left hab) inp)
      (ih₂ (thirdReg a b) b (ne_thirdReg_right hab).symm inp) r
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro n inp r
    have hP := exec_xorReg_after_mul inp a (thirdReg a b) (ne_thirdReg_left hab) _
      (ψ₁.eval inp) (ih₁ a (thirdReg a b) (ne_thirdReg_left hab) inp)
    have hQ := exec_xorReg_after_mul inp (thirdReg a b) b (ne_thirdReg_right hab).symm _
      (ψ₂.eval inp) (ih₂ (thirdReg a b) b (ne_thirdReg_right hab).symm inp)
    have hcomm := execCatalytic_commutator inp a b (thirdReg a b) hab
      (ne_thirdReg_left hab) (ne_thirdReg_right hab) _ _
      (!(ψ₁.eval inp)) (!(ψ₂.eval inp)) hP hQ
    have hfin := exec_xorReg_after_mul inp a b hab _
      (!(ψ₁.eval inp) && !(ψ₂.eval inp)) hcomm r
    simpa [compileCatalyticMul, BoolFormula.eval, Bool.not_and, Bool.not_not] using hfin

/--
**Clean Affine 3-Register Catalytic Simulation of Boolean Formulas
(Ben-Or–Cleve 1992, Theorem 1; Buhrman–Cleve–Koucký–Loff–Speelman, STOC 2014, §3):**
Every Boolean formula `φ` of depth `d` has a reversible 3-register catalytic program `P` of
length at most `6 * 4 ^ d` that, for *every* input `inp` and *every* dirty initial register
state `r : Fin 3 → Bool`, XORs `φ.eval inp` into register `0` and restores registers `1` and `2`
identically.

The construction applies the linear $\mathrm{SL}_3(\mathbb{F}_2)$ compiler `compileCatalyticMul`
twice and toggles source register `1` (`toggle 1`) between the two applications to cancel its
initial value `r 1`. Because `toggle` adds a constant (for example, on `.const true` this sends
the all-zero state to `(1, 0, 0)`, whereas every element of $\mathrm{SL}_3(\mathbb{F}_2)$ fixes
zero), the resulting clean simulation is **affine**, matching the skew instruction model of
Buhrman et al. where adding a constant is allowed.
-/
theorem exists_clean_catalytic_program (φ : BoolFormula) :
    ∃ P : List CatalyticInstr,
      P.length ≤ 6 * 4 ^ φ.depth ∧
      ∀ {n : ℕ} (inp : Fin n → Bool) (r : Fin 3 → Bool),
        execCatalytic inp r P = Function.update r 0 (xor (r 0) (φ.eval inp)) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  let P₀ := compileCatalyticMul φ 0 1 h01
  refine ⟨P₀ ++ [.toggle 1] ++ P₀ ++ [.toggle 1], ?_, ?_⟩
  · have hlen := compileCatalyticMul_length φ 0 1 h01
    simp only [P₀, List.length_append, List.length_cons, List.length_nil] at hlen ⊢
    omega
  · intro n inp r
    have hspec := compileCatalyticMul_spec φ 0 1 h01 inp
    rw [execCatalytic_append, execCatalytic_append, execCatalytic_append,
      hspec, execCatalytic_cons, execCatalytic_nil,
      hspec, execCatalytic_cons, execCatalytic_nil]
    funext k
    by_cases hk0 : k = 0
    · subst hk0
      simp only [CatalyticInstr.exec, Function.update_of_ne h01, Function.update_self,
        Function.update_of_ne h01.symm]
      cases φ.eval inp <;> cases r 0 <;> cases r 1 <;> rfl
    · by_cases hk1 : k = 1
      · subst hk1
        simp only [CatalyticInstr.exec, Function.update_self, Function.update_of_ne h01.symm]
        cases r 1 <;> rfl
      · simp [CatalyticInstr.exec, Function.update, hk0, hk1]

/-! ### Bridge from `BoolFormula` to `ComplexityTheory.CircuitGate` -/

/-- Shift wire references in a `CircuitGate` by `offset`. -/
def shiftGate (offset : ℕ) : CircuitGate → CircuitGate
  | .const b => .const b
  | .input i => .input i
  | .not a => .not (a + offset)
  | .and a b => .and (a + offset) (b + offset)
  | .or a b => .or (a + offset) (b + offset)

private theorem circuitValuesAux_length' {n : ℕ} (inp : Fin n → Bool)
    (acc : List Bool) (gs : List CircuitGate) :
    (circuitValuesAux inp acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [circuitValuesAux]
  | cons g rest ih =>
    simp [circuitValuesAux, ih]
    omega

private theorem circuitValuesAux_append' {n : ℕ} (inp : Fin n → Bool)
    (acc : List Bool) (gs₁ gs₂ : List CircuitGate) :
    circuitValuesAux inp acc (gs₁ ++ gs₂) =
      circuitValuesAux inp (circuitValuesAux inp acc gs₁) gs₂ := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g rest ih => exact ih _

private theorem circuitValuesAux_shift {n : ℕ} (inp : Fin n → Bool)
    (base acc : List Bool) (gs : List CircuitGate) :
    circuitValuesAux inp (base ++ acc) (gs.map (shiftGate base.length)) =
      base ++ circuitValuesAux inp acc gs := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    have hgate :
        circuitEvalOne inp (base ++ acc) (shiftGate base.length g) =
          circuitEvalOne inp acc g := by
      have hget : ∀ a : ℕ, (base ++ acc).getD (a + base.length) false = acc.getD a false := by
        intro a
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel]
      cases g <;> simp only [shiftGate, circuitEvalOne, hget]
    simp only [List.map_cons, circuitValuesAux, hgate, List.append_assoc]
    exact ih (acc ++ [circuitEvalOne inp acc g])

/-- Compile a `BoolFormula` into a straight-line `List CircuitGate` whose last gate is the output. -/
def BoolFormula.toCircuit : BoolFormula → List CircuitGate
  | .const b => [.const b]
  | .input i => [.input i]
  | .not φ =>
      let gs := φ.toCircuit
      gs ++ [.not (gs.length - 1)]
  | .and φ ψ =>
      let gs₁ := φ.toCircuit
      let gs₂ := ψ.toCircuit
      gs₁ ++ gs₂.map (shiftGate gs₁.length) ++ [.and (gs₁.length - 1) (gs₁.length + gs₂.length - 1)]
  | .or φ ψ =>
      let gs₁ := φ.toCircuit
      let gs₂ := ψ.toCircuit
      gs₁ ++ gs₂.map (shiftGate gs₁.length) ++ [.or (gs₁.length - 1) (gs₁.length + gs₂.length - 1)]

private theorem BoolFormula.toCircuit_length_pos (φ : BoolFormula) : 0 < φ.toCircuit.length := by
  cases φ <;> simp [BoolFormula.toCircuit]

private theorem BoolFormula.toCircuit_eval {n : ℕ} (inp : Fin n → Bool) (φ : BoolFormula) :
    circuitEvalAt inp φ.toCircuit (φ.toCircuit.length - 1) = φ.eval inp := by
  induction φ with
  | const b => rfl
  | input i => rfl
  | not ψ ih =>
    have hpos := ψ.toCircuit_length_pos
    unfold circuitEvalAt circuitValues
    simp only [BoolFormula.toCircuit, List.length_append, List.length_cons, List.length_nil]
    rw [circuitValuesAux_append', circuitValuesAux, circuitValuesAux]
    set acc := circuitValuesAux inp [] ψ.toCircuit
    have hacc_len : acc.length = ψ.toCircuit.length := by
      simpa using circuitValuesAux_length' inp [] ψ.toCircuit
    rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hacc_len, Nat.sub_self]
    simpa [circuitEvalOne, circuitEvalAt, circuitValues, acc, BoolFormula.eval] using
      congrArg (fun b : Bool => !b) ih
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    have hpos₁ := ψ₁.toCircuit_length_pos
    have hpos₂ := ψ₂.toCircuit_length_pos
    unfold circuitEvalAt circuitValues
    simp only [BoolFormula.toCircuit, List.length_append, List.length_map, List.length_cons,
      List.length_nil]
    rw [circuitValuesAux_append', circuitValuesAux_append', circuitValuesAux, circuitValuesAux]
    set acc₁ := circuitValuesAux inp [] ψ₁.toCircuit
    have hlen₁ : acc₁.length = ψ₁.toCircuit.length := by
      simpa using circuitValuesAux_length' inp [] ψ₁.toCircuit
    have hshift :
        circuitValuesAux inp acc₁ (ψ₂.toCircuit.map (shiftGate ψ₁.toCircuit.length)) =
          acc₁ ++ circuitValuesAux inp [] ψ₂.toCircuit := by
      have h := circuitValuesAux_shift inp acc₁ [] ψ₂.toCircuit
      simpa [hlen₁] using h
    rw [hshift]
    set acc₂ := circuitValuesAux inp [] ψ₂.toCircuit
    have hlen₂ : acc₂.length = ψ₂.toCircuit.length := by
      simpa using circuitValuesAux_length' inp [] ψ₂.toCircuit
    have htot : (acc₁ ++ acc₂).length = ψ₁.toCircuit.length + ψ₂.toCircuit.length := by
      simp [hlen₁, hlen₂]
    rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), htot, Nat.sub_self]
    have hget₁ : (acc₁ ++ acc₂).getD (ψ₁.toCircuit.length - 1) false = acc₁.getD (ψ₁.toCircuit.length - 1) false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    have hget₂ : (acc₁ ++ acc₂).getD (ψ₁.toCircuit.length + ψ₂.toCircuit.length - 1) false =
        acc₂.getD (ψ₂.toCircuit.length - 1) false := by
      have hidx : ψ₁.toCircuit.length + ψ₂.toCircuit.length - 1 - acc₁.length = ψ₂.toCircuit.length - 1 := by
        omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hidx]
    change (circuitEvalOne inp (acc₁ ++ acc₂)
      (.and (ψ₁.toCircuit.length - 1) (ψ₁.toCircuit.length + ψ₂.toCircuit.length - 1))) =
      (ψ₁.eval inp && ψ₂.eval inp)
    simp only [circuitEvalOne, hget₁, hget₂]
    exact congrArg₂ (· && ·) ih₁ ih₂
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    have hpos₁ := ψ₁.toCircuit_length_pos
    have hpos₂ := ψ₂.toCircuit_length_pos
    unfold circuitEvalAt circuitValues
    simp only [BoolFormula.toCircuit, List.length_append, List.length_map, List.length_cons,
      List.length_nil]
    rw [circuitValuesAux_append', circuitValuesAux_append', circuitValuesAux, circuitValuesAux]
    set acc₁ := circuitValuesAux inp [] ψ₁.toCircuit
    have hlen₁ : acc₁.length = ψ₁.toCircuit.length := by
      simpa using circuitValuesAux_length' inp [] ψ₁.toCircuit
    have hshift :
        circuitValuesAux inp acc₁ (ψ₂.toCircuit.map (shiftGate ψ₁.toCircuit.length)) =
          acc₁ ++ circuitValuesAux inp [] ψ₂.toCircuit := by
      have h := circuitValuesAux_shift inp acc₁ [] ψ₂.toCircuit
      simpa [hlen₁] using h
    rw [hshift]
    set acc₂ := circuitValuesAux inp [] ψ₂.toCircuit
    have hlen₂ : acc₂.length = ψ₂.toCircuit.length := by
      simpa using circuitValuesAux_length' inp [] ψ₂.toCircuit
    have htot : (acc₁ ++ acc₂).length = ψ₁.toCircuit.length + ψ₂.toCircuit.length := by
      simp [hlen₁, hlen₂]
    rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), htot, Nat.sub_self]
    have hget₁ : (acc₁ ++ acc₂).getD (ψ₁.toCircuit.length - 1) false = acc₁.getD (ψ₁.toCircuit.length - 1) false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    have hget₂ : (acc₁ ++ acc₂).getD (ψ₁.toCircuit.length + ψ₂.toCircuit.length - 1) false =
        acc₂.getD (ψ₂.toCircuit.length - 1) false := by
      have hidx : ψ₁.toCircuit.length + ψ₂.toCircuit.length - 1 - acc₁.length = ψ₂.toCircuit.length - 1 := by
        omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hidx]
    change (circuitEvalOne inp (acc₁ ++ acc₂)
      (.or (ψ₁.toCircuit.length - 1) (ψ₁.toCircuit.length + ψ₂.toCircuit.length - 1))) =
      (ψ₁.eval inp || ψ₂.eval inp)
    simp only [circuitEvalOne, hget₁, hget₂]
    exact congrArg₂ (· || ·) ih₁ ih₂

/-- Every `BoolFormula` compiles to a straight-line `List CircuitGate` preserving `circuitEvalAt`. -/
theorem BoolFormula.exists_circuit (φ : BoolFormula) :
    ∃ gs : List CircuitGate, ∃ out : ℕ,
      out < gs.length ∧
      ∀ {n : ℕ} (inp : Fin n → Bool), circuitEvalAt inp gs out = φ.eval inp :=
  ⟨φ.toCircuit, φ.toCircuit.length - 1, Nat.sub_lt φ.toCircuit_length_pos Nat.one_pos,
    fun inp => φ.toCircuit_eval inp⟩

end ComplexityTheory
