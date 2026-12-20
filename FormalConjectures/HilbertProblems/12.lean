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

@[expose] public section

/-!
# Hilbert's Twelfth Problem

*References:*
- D. Hilbert, *Mathematische Probleme*, Göttinger Nachrichten (1900), 253–297
- H. M. Stark, *L-functions at s = 1. II*, Adv. Math. 17 (1975)
-/

namespace Hilbert12

open scoped NumberField
open StarkHilbert12

universe u

/-- Explicit-CFT formulation of Hilbert's 12th problem for arbitrary number fields $K$, with
    $\mathrm{Frob}_p$ matching `frobIndex` on `evalGen m` and exhausting $K^{\mathrm{ab}}$.
    This base contract is proved in the author's formalization at
    `umpolungfish/absolute-shtuka-lean4` (`Imscribing/Millennium/Hilbert12Closure.lean`);
    a Palomar entry for the related Stark generation theorem is pending. -/
@[category research solved, AMS 11]
theorem hilbert_12 (K : Type u) [Field K] [NumberField K] [Algebra K ℂ] :
    ∃ pkg : ExplicitCFTPackage K,
      (∀ (m : RayModulus K),
        let H : IntermediateField K ℂ := IntermediateField.adjoin K (Set.range (pkg.evalGen m))
        have hMem : ∀ idx : pkg.Index m, pkg.evalGen m idx ∈ H :=
          fun idx => IntermediateField.subset_adjoin K _ ⟨idx, rfl⟩
        ∃ (hFD : FiniteDimensional K H),
          letI : FiniteDimensional K H := hFD
          letI : FiniteDimensional ℚ H := FiniteDimensional.trans ℚ K H
          letI : CharZero H :=
            ⟨fun a b hab => Nat.cast_injective (R := ℂ) (by simpa using congrArg Subtype.val hab)⟩
          letI : NumberField H := ⟨⟩
          ∃ (_ : IsGalois K H),
            (∀ g h : H ≃ₐ[K] H, g.trans h = h.trans g) ∧
            (∀ (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
              ¬ (m.finitePart ≤ p.asIdeal) →
              ∃ frob_p : H ≃ₐ[K] H,
                IsFrobeniusAt K H p frob_p ∧
                ∀ idx : pkg.Index m,
                  (frob_p ⟨pkg.evalGen m idx, hMem idx⟩ : ℂ) =
                    pkg.evalGen m (pkg.frobIndex m p idx))) ∧
      (∀ (L : Type u) [Field L] [Algebra K L] [NumberField L]
        [IsGalois K L] (_ : ∀ g h : Gal(L/K), g.trans h = h.trans g),
        ∃ (m : RayModulus K) (ι : L →ₐ[K] ℂ),
          ∀ y : L, ι y ∈ IntermediateField.adjoin K (Set.range (pkg.evalGen m))) := by
  sorry

/-- Ray-class hardened explicit-CFT statement enforcing unramifiedness outside $\mathfrak{m}$
    (finite and infinite places) and Artin ray-class kernel triviality on `frobIndex`. -/
@[category research open, AMS 11]
theorem hilbert_12_hardened (K : Type u) [Field K] [NumberField K] [Algebra K ℂ] :
    ∃ pkg : ExplicitCFTPackage K,
      (∀ (m : RayModulus K),
        let H : IntermediateField K ℂ := IntermediateField.adjoin K (Set.range (pkg.evalGen m))
        have hMem : ∀ idx : pkg.Index m, pkg.evalGen m idx ∈ H :=
          fun idx => IntermediateField.subset_adjoin K _ ⟨idx, rfl⟩
        ∃ (hFD : FiniteDimensional K H),
          letI : FiniteDimensional K H := hFD
          letI : FiniteDimensional ℚ H := FiniteDimensional.trans ℚ K H
          letI : CharZero H :=
            ⟨fun a b hab => Nat.cast_injective (R := ℂ) (by simpa using congrArg Subtype.val hab)⟩
          letI : NumberField H := ⟨⟩
          ∃ (_ : IsGalois K H),
            (∀ g h : H ≃ₐ[K] H, g.trans h = h.trans g) ∧
            (∀ v : NumberField.InfinitePlace K, v ∉ m.infinitePart →
              ∀ w : NumberField.InfinitePlace H, w.comap (algebraMap K H) = v → w.IsUnramified K) ∧
            (∀ (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
              ¬ (m.finitePart ≤ p.asIdeal) →
              IsUnramifiedAt K H p ∧
              ∃ frob_p : H ≃ₐ[K] H,
                IsFrobeniusAt K H p frob_p ∧
                ∀ idx : pkg.Index m,
                  (frob_p ⟨pkg.evalGen m idx, hMem idx⟩ : ℂ) =
                    pkg.evalGen m (pkg.frobIndex m p idx)) ∧
            (∀ (α : 𝓞 K) (ps : List (IsDedekindDomain.HeightOneSpectrum (𝓞 K))),
              IsRayPrincipalUnit m α →
              (ps.map (fun p => p.asIdeal)).prod = Ideal.span {α} →
              ∀ idx : pkg.Index m,
                pkg.evalGen m (ps.foldl (fun acc p => pkg.frobIndex m p acc) idx) =
                  pkg.evalGen m idx)) ∧
      (∀ (L : Type u) [Field L] [Algebra K L] [NumberField L]
        [IsGalois K L] (_ : ∀ g h : Gal(L/K), g.trans h = h.trans g),
        ∃ (m : RayModulus K) (ι : L →ₐ[K] ℂ),
          ∀ y : L, ι y ∈ IntermediateField.adjoin K (Set.range (pkg.evalGen m))) := by
  sorry

end Hilbert12

end
