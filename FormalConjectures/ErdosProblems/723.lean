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
# Erdős Problem 723: The prime power conjecture.

*Reference:* [erdosproblems.com/723](https://www.erdosproblems.com/723)
-/

@[expose] public section

open Configuration
open scoped LinearAlgebra.Projectivization

namespace Erdos723

/--
If there is a finite projective plane of order $n$ then must $n$ be a prime power?
-/
@[category research open, question, AMS 5]
theorem erdos_723 :
    ∀ {P L : Type} (_: Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ pp : ProjectivePlane P L, IsPrimePow pp.order := by
  sorry

/--
These always exist if $n$ is a prime power.
-/
@[category research solved, AMS 5]
theorem erdos_723.variants.prime_power_is_projplane_order :
    ∀ n, IsPrimePow n → ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (pp : ProjectivePlane P L), pp.order = n := by
  intro n hn
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  have : Fact p.Prime := ⟨hp⟩
  classical
  -- the Desarguesian plane `PG(2, 𝔽_{p^k})`, built in Mathlib on `ℙ K (Fin 3 → K)`
  let K := GaloisField p k
  let V := ℙ K (Fin 3 → K)
  let : Fintype V := Fintype.ofFinite V
  refine ⟨V, V, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have hV : Fintype.card V = (p ^ k) ^ 2 + p ^ k + 1 := by
    rw [← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp),
      GaloisField.card p k hk.ne']
    simp [Finset.sum_range_succ]
    ring
  have h := (ProjectivePlane.card_points V V).symm.trans hV
  set m := ProjectivePlane.order V V
  rcases lt_trichotomy m (p ^ k) with hlt | heq | hgt
  · have := Nat.pow_lt_pow_left hlt (two_ne_zero)
    omega
  · exact heq
  · have := Nat.pow_lt_pow_left hgt (two_ne_zero)
    omega

/--
This conjecture has been proved for $n \leq 11$.
-/
@[category research solved, AMS 5]
theorem erdos_723.variants.leq_11 {P L : Type} [Membership P L] [Fintype P] [Fintype L] :
    ∀ pp : ProjectivePlane P L, pp.order ≤ 11 → IsPrimePow pp.order := by
  sorry

/--
It is open whether there exists a projective plane of order 12.
-/
@[category research open, question, AMS 5]
theorem erdos_723.variants.eq_12 :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L) (pp : ProjectivePlane P L),
      pp.order = 12 := by
  sorry

/--
Bruck and Ryser have proved that if $n \equiv 1 (\mod 4)$ or $n \equiv 2 (\mod 4)$ then $n$ must be
the sum of two squares.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000027&version=1"]
theorem erdos_723.variants.bruck_ryser {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (n : ℕ) (pp : ProjectivePlane P L) (hpp : pp.order = n) :
    (n ≡ 1 [MOD 4] ∨ n ≡ 2 [MOD 4]) → ∃ a b, n = a ^ 2 + b ^ 2 := by
  sorry

end Erdos723
