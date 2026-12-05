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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# MathOverflow 357489

*References:*
- [mathoverflow/357489](https://mathoverflow.net/questions/357489)
  (asked by [John C. Baez](https://mathoverflow.net/users/2893/john-c-baez) on April 14, 2020;
  unedited)
- [DM12] A. Distler and J. D. Mitchell, *The number of nilpotent semigroups of degree 3*,
  Electron. J. Combin. **19** (2012), no. 2, Paper 51, [arXiv:1201.3529](https://arxiv.org/abs/1201.3529)
- [KRS76] D. J. Kleitman, B. R. Rothschild, and J. H. Spencer, *The number of semigroups of
  order $n$*, Proc. Amer. Math. Soc. **55** (1976), no. 1, 227–232
- [DFM26] I. Dolinka, D. G. FitzGerald, and J. D. Mitchell, *Semirigidity and the enumeration of
  nilpotent semigroups of index three*, Semigroup Forum **112** (2026), no. 1, 24–47,
  [arXiv:2411.00466](https://arxiv.org/abs/2411.00466)
- [OEIS A027851](https://oeis.org/A027851), [OEIS A001423](https://oeis.org/A001423), and
  [OEIS A023814](https://oeis.org/A023814)

Are asymptotically almost all finite semigroups, up to isomorphism, nilpotent of degree $3$? If
$S(n)$ (OEIS A027851) counts isomorphism classes of semigroups of order $n$ and $S_3(n)$ counts
isomorphism classes of $n$-element semigroups in which every product of three elements takes the
same value, Baez conjectured (making precise a fifty-year folklore statement recorded in [DM12],
whose labelled counterpart for OEIS A023814 is due to [KRS76]) that $\lim_{n \to \infty} S_3(n) /
S(n) = 1$, and also asked about equivalence classes up to isomorphism and anti-isomorphism
(OEIS A001423).
-/

@[expose] public section

namespace Mathoverflow357489

open Filter
open scoped Topology

/-- Associativity of a binary operation on `Fin n`. -/
def Assoc {n : ℕ} (m : Fin n → Fin n → Fin n) : Prop :=
  ∀ a b c, m (m a b) c = m a (m b c)

/-- Nilpotency of degree `3`: associativity together with a constant value for all triple
products. -/
def Nil3 {n : ℕ} (m : Fin n → Fin n → Fin n) : Prop :=
  Assoc m ∧ ∃ z, ∀ a b c, m (m a b) c = z

/-- Strict index-`3` nilpotency: `3`-nilpotent and non-null (`S^3 = {z} ≠ S^2`). -/
def StrictNil3 {n : ℕ} (m : Fin n → Fin n → Fin n) : Prop :=
  Assoc m ∧ ∃ z, (∀ a b c, m (m a b) c = z) ∧ ∃ a b, m a b ≠ z

/-- Two binary operations on `Fin n` are isomorphic if some permutation of `Fin n` intertwines
them. -/
def Iso {n : ℕ} (op op' : Fin n → Fin n → Fin n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (op a b) = op' (σ a) (σ b)

/-- Reversed (opposite) binary operation on `Fin n`. -/
def flipOp {n : ℕ} (op : Fin n → Fin n → Fin n) : Fin n → Fin n → Fin n :=
  fun a b => op b a

/-- Two binary operations on `Fin n` are equivalent if they are isomorphic or anti-isomorphic. -/
def EquivOrAnti {n : ℕ} (m₁ m₂ : Fin n → Fin n → Fin n) : Prop :=
  Iso m₁ m₂ ∨ Iso m₁ (flipOp m₂)

/-- The number of isomorphism classes of binary operations on `Fin n` satisfying `P` (for
`P = Assoc`, this is OEIS A027851). -/
noncomputable def classes (n : ℕ) (P : (Fin n → Fin n → Fin n) → Prop) : ℕ :=
  Nat.card (Quot fun m₁ m₂ : {m // P m} =>
    ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (m₁.1 a b) = m₂.1 (σ a) (σ b))

/-- The number of equivalence classes, up to isomorphism and anti-isomorphism, of binary
operations on `Fin n` satisfying `P` (for `P = Assoc`, this is OEIS A001423). -/
noncomputable def equivClasses (n : ℕ) (P : (Fin n → Fin n → Fin n) → Prop) : ℕ :=
  Nat.card (Quot fun m₁ m₂ : {m // P m} => EquivOrAnti m₁.1 m₂.1)

set_option linter.style.formal_proof_palomar false in
/--
Do `3`-nilpotent semigroups have asymptotic density `1` among all isomorphism classes of
semigroups of order `n` (OEIS A027851), i.e., does `S_3(n) / S(n) → 1` as `n → ∞`?

Resolved affirmatively by orbit-stabilizer weighting coupled with two-tier automorphism rigidity
on enriched peak fibers (together with a self-contained proof of the labelled theorem of [KRS76]).
-/
@[category research solved, question, AMS 5 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-357489/blob/bc99f00e3955a30c8b5ffa7609b20701aff5aa10/Mathoverflow357489.lean#L4285"]
theorem mathoverflow_357489 :
    Tendsto (fun n : ℕ => (classes n Nil3 : ℝ) / (classes n Assoc : ℝ)) atTop (𝓝 1) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Quantitative form of `mathoverflow_357489`: for all sufficiently large `n`, the ratio
`(S(n) - S_3(n)) / S_3(n)` of non-`3`-nilpotent to `3`-nilpotent semigroup isomorphism classes of
order `n` is at most `exp(-(1 / 3) * n)`.
-/
@[category research solved, AMS 5 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-357489/blob/bc99f00e3955a30c8b5ffa7609b20701aff5aa10/Mathoverflow357489.lean#L4247"]
theorem mathoverflow_357489.variants.quantitative :
    ∀ᶠ n : ℕ in atTop,
      ((classes n Assoc - classes n Nil3 : ℕ) : ℝ) / (classes n Nil3 : ℝ) ≤
        Real.exp (-(1 / 3) * (n : ℝ)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Strict index-`3` variant of `mathoverflow_357489` (excluding the unique null semigroup isomorphism
class `S^2 = {z}` for each `n ≥ 1`, following the convention of [DM12]): strictly `3`-nilpotent
semigroups have asymptotic density `1` among all isomorphism classes of semigroups of order `n`.
-/
@[category research solved, AMS 5 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-357489/blob/bc99f00e3955a30c8b5ffa7609b20701aff5aa10/Mathoverflow357489.lean#L4321"]
theorem mathoverflow_357489.variants.strict_nil3 :
    Tendsto (fun n : ℕ => (classes n StrictNil3 : ℝ) / (classes n Assoc : ℝ)) atTop (𝓝 1) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Equivalence-class variant of `mathoverflow_357489` (OEIS A001423, counting semigroups up to
isomorphism and anti-isomorphism, as also discussed in Baez's post and noted via the `2`-to-`1`
quotient map by Y. de Cornulier): `3`-nilpotent semigroups have asymptotic density `1` among all
equivalence classes of semigroups of order `n`.
-/
@[category research solved, AMS 5 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-357489/blob/bc99f00e3955a30c8b5ffa7609b20701aff5aa10/Mathoverflow357489.lean#L4425"]
theorem mathoverflow_357489.variants.equiv_classes :
    Tendsto (fun n : ℕ => (equivClasses n Nil3 : ℝ) / (equivClasses n Assoc : ℝ)) atTop (𝓝 1) := by
  sorry

end Mathoverflow357489

end
