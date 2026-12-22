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
# Supersingular primes of elliptic curves over totally imaginary number fields

Let $E$ be an elliptic curve defined over a number field $K$. A finite place $v$ of $K$ is a
*supersingular prime* for $E$ if $E$ has good reduction at $v$ and the reduced curve is a
supersingular elliptic curve over the residue field $\mathbb{F}_v$. If $\mathbb{F}_v$ has
cardinality $q$ and characteristic $p$, and $a_v = q + 1 - \#\tilde E(\mathbb{F}_v)$ is the trace
of Frobenius, this means that $p \mid a_v$.

Elkies proved in 1987 that every elliptic curve over $\mathbb{Q}$ has infinitely many
supersingular primes, and in 1989 he extended this to elliptic curves over any number field with
at least one real embedding. Whether every elliptic curve over a totally imaginary number field
(equivalently, over an imaginary quadratic field, the smallest open case) has infinitely many
supersingular primes is still open. For curves with complex multiplication the answer is yes, by
Deuring's theorem, since half of all primes are supersingular; the open case is that of curves
without complex multiplication.

*References:*
- N. D. Elkies, *The existence of infinitely many supersingular primes for every elliptic curve
  over $\mathbb{Q}$*, Invent. Math. 89 (1987), 561–567.
- N. D. Elkies, *Supersingular primes for elliptic curves over real number fields*,
  Compositio Math. 72 (1989), 165–172.
- [Wikipedia, Supersingular prime (algebraic number theory)](https://en.wikipedia.org/wiki/Supersingular_prime_(algebraic_number_theory))
- [MathOverflow, For how many primes does an elliptic curve over a totally imaginary field have
  supersingular reduction?](https://mathoverflow.net/questions/115555)
-/

@[expose] public section

open IsDedekindDomain IsLocalRing NumberField WeierstrassCurve

namespace SupersingularPrimesImaginaryFields

variable (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The completion of $K$ at the finite place $v$. -/
abbrev Kv : Type _ := v.adicCompletion K

/-- The ring of integers of the completion of $K$ at $v$. -/
abbrev Ov : Type _ := v.adicCompletionIntegers K

/-- The residue field of $K$ at $v$. -/
abbrev residueField : Type _ := ResidueField (Ov K v)

/-- A minimal Weierstrass model at $v$ of the base change of $E$ to the completion $K_v$. -/
noncomputable def minimalModel (E : WeierstrassCurve K) : WeierstrassCurve (Kv K v) :=
  (E.baseChange (Kv K v)).minimal (Ov K v)

instance (E : WeierstrassCurve K) : (minimalModel K v E).IsMinimal (Ov K v) :=
  inferInstanceAs (((E.baseChange (Kv K v)).minimal (Ov K v)).IsMinimal (Ov K v))

/-- $E$ has good reduction at $v$. -/
def HasGoodReductionAt (E : WeierstrassCurve K) : Prop :=
  (minimalModel K v E).HasGoodReduction (Ov K v)

/-- The reduction of $E$ at $v$, using a minimal model. -/
noncomputable def reductionAt (E : WeierstrassCurve K) : WeierstrassCurve (residueField K v) :=
  (minimalModel K v E).reduction (Ov K v)

/-- The trace of Frobenius $a_v = \#\mathbb{F}_v + 1 - \#\tilde E(\mathbb{F}_v)$ of $E$ at $v$. -/
noncomputable def traceOfFrobenius (E : WeierstrassCurve K) : ℤ :=
  (Nat.card (residueField K v) : ℤ) + 1 - Nat.card (reductionAt K v E).toAffine.Point

/-- The residue characteristic of $v$. -/
noncomputable def residueChar : ℕ := ringChar (residueField K v)

/-- $v$ is a *supersingular prime* for $E$ if $E$ has good reduction at $v$ and the residue
characteristic $p$ divides the trace of Frobenius $a_v$. -/
def IsSupersingularPrime (E : WeierstrassCurve K) : Prop :=
  HasGoodReductionAt K v E ∧ (residueChar K v : ℤ) ∣ traceOfFrobenius K v E

/-- The set of supersingular primes of $E$. -/
def supersingularPrimes (E : WeierstrassCurve K) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | IsSupersingularPrime K v E}

/--
**Infinitely many supersingular primes over totally imaginary fields.** Let $K$ be a totally
imaginary number field and $E$ an elliptic curve over $K$. Then there are infinitely many finite
places $v$ of $K$ at which $E$ has supersingular reduction.
-/
@[category research open, AMS 11 14]
theorem infinite_supersingularPrimes (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (E : WeierstrassCurve K) [E.IsElliptic] : (supersingularPrimes K E).Infinite := by
  sorry

/-! ### Sanity checks -/

/-- $\mathbb{Q}$ is not totally imaginary. -/
@[category test, AMS 11 14]
theorem not_isTotallyComplex_rat : ¬ IsTotallyComplex ℚ := by
  intro h
  have := h.complexEmbedding_not_isReal (algebraMap ℚ ℂ)
  apply this
  ext
  simp

instance : NeZero 4 := ⟨by norm_num⟩

instance : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
  CyclotomicField.isCyclotomicExtension _ _

/-- The Gaussian field $\mathbb{Q}(i) = \mathbb{Q}(\zeta_4)$ is totally imaginary, so the open
conjecture applies to elliptic curves over it. -/
@[category test, AMS 11 14]
theorem isTotallyComplex_cyclotomicField_four : IsTotallyComplex (CyclotomicField 4 ℚ) :=
  IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) _ (by norm_num)

/-- A totally imaginary number field has no real place. -/
@[category test, AMS 11 14]
theorem not_exists_isReal_of_isTotallyComplex (K : Type*) [Field K] [IsTotallyComplex K] :
    ¬ ∃ w : InfinitePlace K, w.IsReal := by
  rintro ⟨w, hw⟩
  have := InfinitePlace.isReal_iff.mp hw
  exact (IsTotallyComplex.complexEmbedding_not_isReal w.embedding) this

end SupersingularPrimesImaginaryFields
