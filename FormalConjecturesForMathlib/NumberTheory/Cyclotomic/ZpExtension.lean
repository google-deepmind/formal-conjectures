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

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Layers of the cyclotomic $\mathbb{Z}_p$-extension of a number field

This file defines the conductor `cyclotomicConductor` and predicates `IsRatCyclotomicZpLayer`
and `IsCyclotomicZpLayer` characterizing finite layers of the cyclotomic $\mathbb{Z}_p$-extension
of $\mathbb{Q}$ and of an arbitrary number field $K$.
-/

namespace NumberField

/-- The cyclotomic conductor whose cyclotomic field contains the `n`-th layer of the cyclotomic
`Z_p`-extension of `Q`. -/
def cyclotomicConductor (p n : ℕ) : ℕ :=
  if p = 2 then 2 ^ (n + 2) else p ^ (n + 1)

/-- A model of the `n`-th layer $B_n$ of the cyclotomic `Z_p`-extension of `Q`. For odd `p`
this is the unique subfield of degree `p ^ n` in the `p ^ (n + 1)`-st cyclotomic field. For
`p = 2` it is the maximal real subfield of the `2 ^ (n + 2)`-nd cyclotomic field. -/
def IsRatCyclotomicZpLayer (p n : ℕ) (F : Type) [Field F] [NumberField F] : Prop :=
  Module.finrank ℚ F = p ^ n ∧
    Nonempty (F →ₐ[ℚ] CyclotomicField (cyclotomicConductor p n) ℚ) ∧
      (p = 2 → NumberField.IsTotallyReal F)

/-- A model of the composite layer $K B_n$ in the cyclotomic `Z_p`-extension of a number field
`K`, where $B_n$ is the `n`-th rational layer of degree $p^n$.

Note on indexing: if $K$ already contains $B_r$ for some maximal $r > 0$, then $K B_n = K$ for
$n \le r$ and $[K B_n : K] = p^{n - r}$ for $n \ge r$. Thus this enumerates the standard relative
layers of the cyclotomic $\mathbb{Z}_p$-extension of $K$ with an initial finite shift. -/
def IsCyclotomicZpLayer (p n : ℕ) (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F),
    IsRatCyclotomicZpLayer p n F ∧
      ∃ _ : Algebra F L, IntermediateField.adjoin K (Set.range (algebraMap F L)) = ⊤

/-- The field `Q` is the zeroth layer of every cyclotomic `Z_p`-extension of `Q`. -/
theorem isRatCyclotomicZpLayer_zero {p : ℕ} (hp : p.Prime) :
    IsRatCyclotomicZpLayer p 0 ℚ := by
  have : NeZero (cyclotomicConductor p 0) := ⟨by
    unfold cyclotomicConductor
    split_ifs with h2
    · norm_num
    · exact pow_ne_zero _ hp.ne_zero⟩
  refine ⟨by simp, ⟨IsScalarTower.toAlgHom ℚ ℚ _⟩, ?_⟩
  intro _
  infer_instance

end NumberField
