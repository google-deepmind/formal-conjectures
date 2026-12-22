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
# Weber's class number problem

Let $\mathbb{B}_n = \mathbb{Q}(\zeta_{2^{n+2}})^+$ be the maximal real subfield of the
$2^{n+2}$-th cyclotomic field, so that $[\mathbb{B}_n : \mathbb{Q}] = 2^n$ and
$\mathbb{Q} = \mathbb{B}_0 \subset \mathbb{B}_1 \subset \mathbb{B}_2 \subset \cdots$.
The union $\bigcup_n \mathbb{B}_n$ is the cyclotomic $\mathbb{Z}_2$-extension of $\mathbb{Q}$.

**Weber's class number problem** asks whether every $\mathbb{B}_n$ has class number $1$.
Weber proved this for $n \le 5$ (i.e. up to $\mathbb{B}_5 \subset \mathbb{Q}(\zeta_{128})$),
and it is now known for $n \le 6$; the general case is open.

*References:*
- H. Weber, *Theorie der Abel'schen Zahlkörper*, Acta Math. 8 (1886).
- H. Yoshizaki, *Weber's class number problem and its variants*,
  [arXiv:2211.15201](https://arxiv.org/abs/2211.15201).
- [Wikipedia, Cyclotomic field](https://en.wikipedia.org/wiki/Cyclotomic_field)
- [OEIS A055513](https://oeis.org/A055513)
-/

@[expose] public section

open NumberField Algebra

namespace WeberClassNumberProblem

/-- The `n`-th layer `B_n = ℚ(ζ_{2^(n+2)})⁺` of the cyclotomic `ℤ₂`-extension of `ℚ`. -/
abbrev weberField (n : ℕ) : Type :=
  maximalRealSubfield (CyclotomicField (2 ^ (n + 2)) ℚ)

instance neZero_two_pow (n : ℕ) : NeZero (2 ^ (n + 2)) := ⟨by positivity⟩

instance isCyclotomicExtension_two_pow (n : ℕ) :
    IsCyclotomicExtension {2 ^ (n + 2)} ℚ (CyclotomicField (2 ^ (n + 2)) ℚ) :=
  CyclotomicField.isCyclotomicExtension _ _

/-- `ℚ(ζ_{2^(n+2)})` is a CM field for every `n`. -/
instance isCMField_two_pow (n : ℕ) : IsCMField (CyclotomicField (2 ^ (n + 2)) ℚ) :=
  IsCyclotomicExtension.Rat.isCMField _ ⟨2 ^ (n + 2), Set.mem_singleton _, by
    have : 4 ≤ 2 ^ (n + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩

/--
**Weber's class number problem.** For every `n`, the maximal real subfield of the
`2^(n+2)`-th cyclotomic field has class number `1`.
-/
@[category research open, AMS 11]
theorem weber_class_number_problem (n : ℕ) : classNumber (weberField n) = 1 := by
  sorry

/-! ### Sanity checks -/

/-- `B_n` is a number field. -/
@[category test, AMS 11]
theorem numberField_weberField (n : ℕ) : NumberField (weberField n) := inferInstance

/-- `B_n` is totally real. -/
@[category test, AMS 11]
theorem isTotallyReal_weberField (n : ℕ) : IsTotallyReal (weberField n) := inferInstance

/-- `B_n` has degree `2^n` over `ℚ`. -/
@[category test, AMS 11]
theorem finrank_weberField (n : ℕ) : Module.finrank ℚ (weberField n) = 2 ^ n := by
  have h1 : Module.finrank ℚ (CyclotomicField (2 ^ (n + 2)) ℚ) = (2 ^ (n + 2)).totient :=
    IsCyclotomicExtension.Rat.finrank _ _
  have h2 := Module.finrank_mul_finrank ℚ (weberField n) (CyclotomicField (2 ^ (n + 2)) ℚ)
  have h3 : Module.finrank (weberField n) (CyclotomicField (2 ^ (n + 2)) ℚ) = 2 :=
    IsQuadraticExtension.finrank_eq_two _ _
  rw [h3, h1] at h2
  have ht : (2 ^ (n + 2)).totient = 2 ^ (n + 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  rw [ht] at h2
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
  omega

/-- `B_0 = ℚ`. -/
noncomputable def ratRingEquivWeberFieldZero : ℚ ≃+* weberField 0 :=
  RingEquiv.ofBijective (algebraMap ℚ (weberField 0))
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (by simpa using finrank_weberField 0))

/-- The Weber problem holds for `n = 0`, since `B_0 = ℚ` has class number `1`. -/
@[category test, AMS 11]
theorem classNumber_weberField_zero : classNumber (weberField 0) = 1 := by
  let e : ℤ ≃+* 𝓞 (weberField 0) :=
    Rat.ringOfIntegersEquiv.symm.trans (RingOfIntegers.mapRingEquiv ratRingEquivWeberFieldZero)
  exact classNumber_eq_one_iff.mpr (IsPrincipalIdealRing.of_surjective e e.surjective)

end WeberClassNumberProblem
