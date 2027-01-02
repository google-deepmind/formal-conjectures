/-
Copyright 2025 The Formal Conjectures Authors.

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
# Kummer–Vandiver conjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Kummer%E2%80%93Vandiver_conjecture)
- [HHO17] Hart, W., Harvey, D. and Ong, W., *Irregular primes to two billion*.
  Math. Comp. 86 (2017), 3031–3049.
-/

@[expose] public section

open NumberField CyclotomicField IsCyclotomicExtension

namespace KummerVandiver

/--
The **Kummer–Vandiver conjecture** states that for every prime $p$, $p$ does not divide the class
number $h^+(\mathbb{Q}(\zeta_p))$ of the maximal real subfield of $\mathbb{Q}(\zeta_p)$.
-/
@[category research open, AMS 11]
theorem kummer_vandiver (p : ℕ) [Fact p.Prime] :
    ¬ p ∣ classNumber (maximalRealSubfield (CyclotomicField p ℚ)) := by
  sorry

/--
Hart, Harvey, and Ong [HHO17] verified the Kummer–Vandiver conjecture for all primes $p < 2^{31}$.
-/
@[category research solved, AMS 11]
theorem kummer_vandiver.variants.lt_two_pow_thirtyOne (p : ℕ) [Fact p.Prime]
    (hp : p < 2 ^ 31) :
    ¬ p ∣ classNumber (maximalRealSubfield (CyclotomicField p ℚ)) := by
  sorry

/-- Sanity check: the Kummer–Vandiver conjecture holds for $p = 2$, where
$\mathbb{Q}(\zeta_2)^+ = \mathbb{Q}$ has class number $1$. -/
@[category test, AMS 11]
theorem kummer_vandiver.variants.two :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ¬ 2 ∣ classNumber (maximalRealSubfield (CyclotomicField 2 ℚ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclotomicExtension {2} ℚ (CyclotomicField 2 ℚ) :=
    CyclotomicField.isCyclotomicExtension 2 ℚ
  have hfin : Module.finrank ℚ (CyclotomicField 2 ℚ) = 1 := by
    rw [IsCyclotomicExtension.finrank (n := 2) (CyclotomicField 2 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide))]
    decide
  have hle : Module.finrank ℚ (maximalRealSubfield (CyclotomicField 2 ℚ)) ≤ 1 :=
    hfin ▸ LinearMap.finrank_le_finrank_of_injective
      (f := (IsScalarTower.toAlgHom ℚ (maximalRealSubfield (CyclotomicField 2 ℚ))
        (CyclotomicField 2 ℚ)).toLinearMap) (RingHom.injective _)
  have hsub : Module.finrank ℚ (maximalRealSubfield (CyclotomicField 2 ℚ)) = 1 :=
    le_antisymm hle Module.finrank_pos
  have hinj : Function.Injective
      (Algebra.ofId ℚ (maximalRealSubfield (CyclotomicField 2 ℚ))) := RingHom.injective _
  have hbi : Function.Bijective
      (Algebra.ofId ℚ (maximalRealSubfield (CyclotomicField 2 ℚ))) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (Algebra.ofId ℚ (maximalRealSubfield (CyclotomicField 2 ℚ))).toLinearMap)
      (by rw [Module.finrank_self, hsub])).mp hinj⟩
  let heq := AlgEquiv.ofBijective (Algebra.ofId ℚ (maximalRealSubfield (CyclotomicField 2 ℚ))) hbi
  have hsurj :
      Function.Surjective (algebraMap ℤ (𝓞 (maximalRealSubfield (CyclotomicField 2 ℚ)))) := by
    rintro ⟨x, hx⟩
    obtain ⟨q, rfl⟩ := hbi.2 x
    have hq : IsIntegral ℤ q := by
      have := hx.map (heq.symm.toAlgHom.restrictScalars ℤ)
      simpa [heq] using this
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    exact ⟨n, Subtype.ext (by
      change algebraMap ℤ (maximalRealSubfield (CyclotomicField 2 ℚ)) n =
        algebraMap ℚ (maximalRealSubfield (CyclotomicField 2 ℚ)) (algebraMap ℤ ℚ n)
      exact IsScalarTower.algebraMap_apply ℤ ℚ _ n)⟩
  have hcard : classNumber (maximalRealSubfield (CyclotomicField 2 ℚ)) = 1 :=
    classNumber_eq_one_iff.mpr (IsPrincipalIdealRing.of_surjective _ hsurj)
  rw [hcard]
  decide

end KummerVandiver
