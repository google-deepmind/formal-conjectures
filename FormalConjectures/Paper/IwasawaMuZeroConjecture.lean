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

/-!
# Iwasawa's $\mu = 0$ conjecture

Let $K$ be a number field and $p$ a prime. Write $K_n$ for the $n$-th layer of the
cyclotomic $\mathbb{Z}_p$-extension of $K$, and $h_n$ for the class number of $K_n$. Iwasawa
proved that the exponent of $p$ in $h_n$ has the form $\mu p^n + \lambda n + \nu$ for all
sufficiently large $n$. He conjectured that $\mu = 0$ for every number field and every prime,
equivalently that this exponent is $O(n)$.

Ferrero and Washington proved the conjecture when $K/\mathbb{Q}$ is abelian. The general case
remains open.

*References:*
- [Iw73] K. Iwasawa, *On the $\mu$-invariants of $\mathbb{Z}_\ell$-extensions*, Number Theory,
  Algebraic Geometry and Commutative Algebra, in honor of Y. Akizuki, Kinokuniya, 1973, 1–11.
- [FW79] B. Ferrero and L. C. Washington, *The Iwasawa invariant $\mu_p$ vanishes for abelian
  number fields*, Ann. of Math. **109** (1979), 377–395.

*AMS classification:* 11R23, 11R29.
-/

@[expose] public section

open NumberField Polynomial

namespace IwasawaMuZeroConjecture

/-- The cyclotomic conductor whose cyclotomic field contains the `n`-th layer of the cyclotomic
`Z_p`-extension of `Q`. -/
def cyclotomicConductor (p n : ℕ) : ℕ :=
  if p = 2 then 2 ^ (n + 2) else p ^ (n + 1)

/-- A model of the `n`-th layer of the cyclotomic `Z_p`-extension of `Q`. For odd `p` this is the
unique subfield of degree `p ^ n` in the `p ^ (n + 1)`-st cyclotomic field. For `p = 2` it is the
maximal real subfield of the `2 ^ (n + 2)`-nd cyclotomic field. -/
def IsRatCyclotomicZpLayer (p n : ℕ) (F : Type) [Field F] [NumberField F] : Prop :=
  Module.finrank ℚ F = p ^ n ∧
    Nonempty (F →ₐ[ℚ] CyclotomicField (cyclotomicConductor p n) ℚ) ∧
      (p = 2 → NumberField.IsTotallyReal F)

/-- A model of the `n`-th layer of the cyclotomic `Z_p`-extension of a number field `K`. -/
def IsCyclotomicZpLayer (p n : ℕ) (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F),
    IsRatCyclotomicZpLayer p n F ∧
      ∃ _ : Algebra F L, IntermediateField.adjoin K (Set.range (algebraMap F L)) = ⊤

/-- The class number of every number field is positive. -/
@[category test, AMS 11]
theorem classNumber_pos (K : Type) [Field K] [NumberField K] :
    0 < NumberField.classNumber K :=
  NumberField.classNumber_pos K

/-- The class number of `Q` is `1`. -/
@[category test, AMS 11]
theorem classNumber_rat : NumberField.classNumber ℚ = 1 :=
  Rat.classNumber_eq

/-- The `p`-adic valuation of `1` is zero. -/
@[category test, AMS 11]
theorem multiplicity_one {p : ℕ} (hp : Nat.Prime p) : multiplicity p 1 = 0 :=
  multiplicity_eq_zero_of_not_dvd hp.not_dvd_one

/-- A sequence bounded independently of `n` is `O(n)`. -/
@[category test, AMS 11]
theorem bounded_valuation_is_bigO {v : ℕ → ℕ} {C : ℕ} (h : ∀ n, v n ≤ C) :
    ∀ n, v n ≤ C * (n + 1) := by
  intro n
  exact (h n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))

/-- The field `Q` is the zeroth layer of every cyclotomic `Z_p`-extension of `Q`. -/
@[category test, AMS 11]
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

/--
Iwasawa's $\mu = 0$ conjecture. For every number field `K` and every prime `p`, the exponent of
`p` in the class number of the `n`-th layer of the cyclotomic `Z_p`-extension of `K` is `O(n)`.
-/
@[category research open, AMS 11]
theorem iwasawa_mu_zero_conjecture :
    ∀ (K : Type) [Field K] [NumberField K] (p : ℕ), p.Prime →
      ∃ C : ℕ, ∀ n : ℕ, ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
        IsCyclotomicZpLayer p n K L →
          multiplicity p (NumberField.classNumber L) ≤ C * (n + 1) := by
  sorry

end IwasawaMuZeroConjecture
