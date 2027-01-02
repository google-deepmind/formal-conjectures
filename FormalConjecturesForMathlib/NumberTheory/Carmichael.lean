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

public import Mathlib
public import FormalConjecturesForMathlib.Data.Nat.Prime.Composite

open scoped Nat

@[expose] public section

/-!
# Carmichael Numbers

*References:*
 - [Wikipedia](https://en.wikipedia.org/wiki/Carmichael_number)
-/

/--
A Carmichael number is a composite number `n` such that for all `b ≥ 1`,
we have `b^n ≡ b (mod n)`.
-/
def IsCarmichael (n : ℕ) : Prop :=
  ∀ b ≥ 1, n.Coprime b → n.FermatPsp b

/-- The Formal Conjectures Carmichael predicate agrees with Mathlib's `Nat.IsCarmichael`. -/
theorem isCarmichael_iff_nat_isCarmichael (n : ℕ) : IsCarmichael n ↔ n.IsCarmichael := by
  constructor
  · intro h
    have h1 := h 1 le_rfl (Nat.coprime_one_right n)
    have h2 : 2 < n := by
      by_contra hle
      interval_cases n
      · simp [Nat.FermatPsp, Nat.ProbablePrime] at h1
      · simp [Nat.FermatPsp, Nat.ProbablePrime] at h1
      · exact h1.2.1 Nat.prime_two
    refine ⟨h2, h1.2.1, fun b hb => ?_⟩
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · have hn1 : n = 1 := Nat.coprime_zero_left n |>.mp hb
      omega
    · exact (h b hbpos hb.symm).1
  · intro h b hb hcop
    exact ⟨h.2.2 b hcop.symm, h.2.1, by have := h.1; omega⟩

/-- A composite Carmichael number is squarefree. -/
theorem squarefree_of_isCarmichael {a : ℕ} (_ : a.Composite) (ha₂ : IsCarmichael a) :
    Squarefree a :=
  ((isCarmichael_iff_nat_isCarmichael a).mp ha₂).squarefree

/-- **Korselt's criterion.** A composite number `a` is Carmichael if and only if it is squarefree
and, for all prime `p` dividing `a`, we have `p - 1 ∣ a - 1`. -/
theorem korselts_criterion (a : ℕ) (ha₁ : a.Composite) :
    IsCarmichael a ↔ Squarefree a ∧
      ∀ p, p.Prime → p ∣ a → (p - 1 : ℕ) ∣ (a - 1 : ℕ) := by
  rw [isCarmichael_iff_nat_isCarmichael, Nat.isCarmichael_iff_korselt]
  obtain ⟨ha1, ha2⟩ := ha₁
  constructor
  · rintro ⟨-, -, hsq, hdvd⟩
    exact ⟨hsq, hdvd⟩
  · rintro ⟨hsq, hdvd⟩
    refine ⟨?_, ha2, hsq, hdvd⟩
    exact lt_of_le_of_ne ha1 fun heq => ha2 (heq ▸ Nat.prime_two)

/-- Korselt's criterion for a concrete composite `n`, with the prime divisors of `n` read off
from its prime factorization. -/
theorem isCarmichael_of_primeFactorsList {n : ℕ} (hn : n.Composite)
    (hsq : n.primeFactorsList.Nodup)
    (hdvd : ∀ p ∈ n.primeFactorsList, (p - 1 : ℕ) ∣ (n - 1 : ℕ)) : IsCarmichael n := by
  refine (korselts_criterion n hn).mpr
    ⟨(Nat.squarefree_iff_nodup_primeFactorsList (by have := hn.1; omega)).mpr hsq, fun p hp hpn => ?_⟩
  exact hdvd p ((Nat.mem_primeFactorsList (by have := hn.1; omega)).mpr ⟨hp, hpn⟩)
