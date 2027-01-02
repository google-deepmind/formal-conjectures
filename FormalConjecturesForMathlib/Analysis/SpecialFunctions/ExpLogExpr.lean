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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-!
# Elementary exponential-logarithmic expressions

This file defines `Real.ExpLogExpr`, a syntactic AST for univariate elementary
exponential-logarithmic expressions built from rational constants, a single real
variable `x`, field operations (`+`, `-`, `*`, `/`), `Real.exp`, `Real.log`, and
`Real.rpow`, together with its total semantic evaluation
`Real.ExpLogExpr.eval : Real.ExpLogExpr → ℝ → ℝ`, a non-oscillatory domain predicate
`Real.ExpLogExpr.EventuallyWellDefined`, and a constructive proof that
`Real.ExpLogExpr` is countable.

Note on total evaluation: Mathlib's `Real.rpow` is total on `ℝ × ℝ`, and for negative
bases `a < 0` it evaluates via `Real.rpow_def_of_neg` with a factor `Real.cos (π * b)`
(so e.g. `(.rpow (.rat (-1)) .var).eval x = Real.cos (π * x)` oscillates even on `ℕ`).
To obtain genuine non-oscillatory real Hardy-field semantics, use `EventuallyWellDefined`,
which requires every `.log` argument and `.rpow` base to be strictly positive (and every
`.div` denominator nonzero) for all sufficiently large real inputs.

Restricting the unknown answer in asymptotic value questions (such as Erdős Problem 142)
to `Real.ExpLogExpr` prevents self-referential trivializations of the form `f := r_k`
while remaining expressive enough to represent all standard asymptotic shapes in additive
combinatorics (e.g. $N \exp(-c (\log N)^\alpha)$ and $N (\log \log N)^{-c}$).
-/

namespace Real

/-- Syntactic AST for univariate elementary exponential-logarithmic expressions over `ℚ`. -/
inductive ExpLogExpr : Type where
  | rat  : ℚ → ExpLogExpr
  | var  : ExpLogExpr
  | add  : ExpLogExpr → ExpLogExpr → ExpLogExpr
  | sub  : ExpLogExpr → ExpLogExpr → ExpLogExpr
  | mul  : ExpLogExpr → ExpLogExpr → ExpLogExpr
  | div  : ExpLogExpr → ExpLogExpr → ExpLogExpr
  | exp  : ExpLogExpr → ExpLogExpr
  | log  : ExpLogExpr → ExpLogExpr
  | rpow : ExpLogExpr → ExpLogExpr → ExpLogExpr
  deriving DecidableEq

namespace ExpLogExpr

/-- Real semantic evaluation of an elementary exponential-logarithmic expression at `x : ℝ`. -/
noncomputable def eval : ExpLogExpr → ℝ → ℝ
  | .rat q, _     => (q : ℝ)
  | .var, x       => x
  | .add a b, x   => a.eval x + b.eval x
  | .sub a b, x   => a.eval x - b.eval x
  | .mul a b, x   => a.eval x * b.eval x
  | .div a b, x   => a.eval x / b.eval x
  | .exp a, x     => Real.exp (a.eval x)
  | .log a, x     => Real.log (a.eval x)
  | .rpow a b, x  => (a.eval x) ^ (b.eval x)

/-- Pointwise real-domain well-definedness of `e : ExpLogExpr` at `x : ℝ`:
every `.log` argument and `.rpow` base is strictly positive and every `.div` denominator
is nonzero at `x`. This excludes oscillatory negative-base evaluations of `Real.rpow`. -/
def WellDefinedAt : ExpLogExpr → ℝ → Prop
  | .rat _, _    => True
  | .var, _      => True
  | .add a b, x  => a.WellDefinedAt x ∧ b.WellDefinedAt x
  | .sub a b, x  => a.WellDefinedAt x ∧ b.WellDefinedAt x
  | .mul a b, x  => a.WellDefinedAt x ∧ b.WellDefinedAt x
  | .div a b, x  => a.WellDefinedAt x ∧ b.WellDefinedAt x ∧ b.eval x ≠ 0
  | .exp a, x    => a.WellDefinedAt x
  | .log a, x    => a.WellDefinedAt x ∧ 0 < a.eval x
  | .rpow a b, x => a.WellDefinedAt x ∧ b.WellDefinedAt x ∧ 0 < a.eval x

/-- Eventual real-domain well-definedness (positive `.log` arguments and `.rpow` bases
and nonzero `.div` denominators for all sufficiently large `x : ℝ`), matching classical
non-oscillatory Hardy-field semantics. -/
def EventuallyWellDefined (e : ExpLogExpr) : Prop :=
  ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → e.WellDefinedAt x

/-- Subexponential template $x \exp(-c (\log x)^\alpha)$ as an `ExpLogExpr`. -/
def subexpTemplate (c α : ℚ) : ExpLogExpr :=
  .mul .var (.exp (.mul (.rat (-c)) (.rpow (.log .var) (.rat α))))

/-- Iterated-logarithmic template $x (\log \log x)^{-c}$ as an `ExpLogExpr`. -/
def logLogTemplate (c : ℚ) : ExpLogExpr :=
  .mul .var (.rpow (.log (.log .var)) (.rat (-c)))

@[simp]
theorem eval_subexpTemplate (c α : ℚ) (x : ℝ) :
    (subexpTemplate c α).eval x = x * Real.exp (-(c : ℝ) * (Real.log x) ^ (α : ℝ)) := by
  simp [subexpTemplate, eval]

@[simp]
theorem eval_logLogTemplate (c : ℚ) (x : ℝ) :
    (logLogTemplate c).eval x = x * (Real.log (Real.log x)) ^ (-(c : ℝ)) := by
  simp [logLogTemplate, eval]

def encodeInt (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

theorem encodeInt_injective : Function.Injective encodeInt := by
  intro z1 z2 h
  unfold encodeInt at h
  by_cases h1 : 0 ≤ z1 <;> by_cases h2 : 0 ≤ z2 <;> simp [h1, h2] at h <;> omega

def encodeRat (q : ℚ) : ℕ :=
  Nat.pair (encodeInt q.num) q.den

theorem encodeRat_injective : Function.Injective encodeRat := by
  intro q1 q2 h
  have hp := Nat.pair_eq_pair.mp h
  exact Rat.ext (encodeInt_injective hp.1) hp.2

/-- Explicit injective Gödel numbering `ExpLogExpr → ℕ`. -/
def encode : ExpLogExpr → ℕ
  | .rat q    => Nat.pair 0 (encodeRat q)
  | .var      => Nat.pair 1 0
  | .add a b  => Nat.pair 2 (Nat.pair (encode a) (encode b))
  | .sub a b  => Nat.pair 3 (Nat.pair (encode a) (encode b))
  | .mul a b  => Nat.pair 4 (Nat.pair (encode a) (encode b))
  | .div a b  => Nat.pair 5 (Nat.pair (encode a) (encode b))
  | .exp a    => Nat.pair 6 (encode a)
  | .log a    => Nat.pair 7 (encode a)
  | .rpow a b => Nat.pair 8 (Nat.pair (encode a) (encode b))

theorem encode_injective : Function.Injective encode := by
  intro e1
  induction e1 with
  | rat q1 =>
    intro e2 h
    cases e2 with
    | rat q2 =>
      simp only [encode, Nat.pair_eq_pair] at h
      exact congrArg rat (encodeRat_injective h.2)
    | _ => simp only [encode, Nat.pair_eq_pair] at h; exact absurd h.1 (by decide)
  | var =>
    intro e2 h
    cases e2 with
    | var => rfl
    | _ => simp only [encode, Nat.pair_eq_pair] at h; exact absurd h.1 (by decide)
  | add a1 b1 iha ihb =>
    intro e2 h
    cases e2 with
    | add a2 b2 =>
      simp only [encode, Nat.pair_eq_pair] at h
      rw [iha h.2.1, ihb h.2.2]
    | _ => simp only [encode, Nat.pair_eq_pair] at h; exact absurd h.1 (by decide)
  | sub a1 b1 iha ihb =>
    intro e2 h
    cases e2 with
    | sub a2 b2 =>
      simp only [encode, Nat.pair_eq_pair] at h
      rw [iha h.2.1, ihb h.2.2]
    | _ => simp only [encode, Nat.pair_eq_pair] at h; exact absurd h.1 (by decide)
  | mul a1 b1 iha ihb =>
    intro e2 h
    cases e2 with
    | mul a2 b2 =>
      simp only [encode, Nat.pair_eq_pair] at h
      rw [iha h.2.1, ihb h.2.2]
    | _ => simp only [encode, Nat.pair_eq_pair] at h; exact absurd h.1 (by decide)
  | div a1 b1 iha ihb =>
    intro e2 h
    cases e2 with
    | div a2 b2 =>
      simp only [encode, Nat.pair_eq_pair] at h
      rw [iha h.2.1, ihb h.2.2]
    | _ => simp only [encode, Nat.pair_eq_pair] at h; exact absurd h.1 (by decide)
  | exp a1 iha =>
    intro e2 h
    cases e2 with
    | exp a2 =>
      simp only [encode, Nat.pair_eq_pair] at h
      rw [iha h.2]
    | _ => simp only [encode, Nat.pair_eq_pair] at h; exact absurd h.1 (by decide)
  | log a1 iha =>
    intro e2 h
    cases e2 with
    | log a2 =>
      simp only [encode, Nat.pair_eq_pair] at h
      rw [iha h.2]
    | _ => simp only [encode, Nat.pair_eq_pair] at h; exact absurd h.1 (by decide)
  | rpow a1 b1 iha ihb =>
    intro e2 h
    cases e2 with
    | rpow a2 b2 =>
      simp only [encode, Nat.pair_eq_pair] at h
      rw [iha h.2.1, ihb h.2.2]
    | _ => simp only [encode, Nat.pair_eq_pair] at h; exact absurd h.1 (by decide)

instance : Countable ExpLogExpr :=
  ⟨⟨encode, encode_injective⟩⟩

end ExpLogExpr
end Real
