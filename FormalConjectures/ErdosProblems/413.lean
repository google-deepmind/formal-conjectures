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
# Erdős Problem 413

*References:*
- [erdosproblems.com/413](https://www.erdosproblems.com/413)
- [A5236](https://oeis.org/A5236)
- [La26] Lau, C. F., *On the Number of Prime Factors of Consecutive Integers*.
  [arXiv:2604.15042](https://arxiv.org/abs/2604.15042) (2026).

Erdős called a natural number `n` a *barrier* for `ω`, the number of distinct prime divisors,
if `m + ω(m) ≤ n` for all `m < n`. He believed there should be infinitely many such barriers, and
even posed a relaxed variant asking whether there is some `ε > 0` for which infinitely many `n`
satisfy `m + ε · ω(m) ≤ n` for every `m < n`.
-/

@[expose] public section

open ArithmeticFunction
open scoped omega Omega

namespace Erdos413

/-- `IsBarrier f n` means `n` is a barrier for the real-valued function `f`,
i.e. `(m : ℝ) + f m ≤ (n : ℝ)` for all `m < n`. -/
def IsBarrier (f : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ m < n, (m : ℝ) + f m ≤ n

/-- Are there infinitely many barriers for `ω`? -/
@[category research open, question, AMS 11]
theorem erdos_413.parts.i :
    { n | IsBarrier (fun m => ω m) n }.Infinite := by
  sorry

/-- `expProd n` is `∏ kᵢ` when `n = ∏ pᵢ ^ kᵢ`, i.e. the product of the prime exponents of `n`. -/
def expProd (n : ℕ) : ℕ :=
  n.factorization.prod fun _ e => e

/-- Erdős proved that the barrier set for `expProd` is infinite and even has positive density.

`HasPosDensity` is the right reading rather than positive lower density. In [Er79d] this is
Theorem 1, "the density of integers satisfying (2) is positive", where `d₀(n) = ∏ αᵢ` is
`expProd`. The averaging argument there bounds the density below, but Erdős states the existence
separately on the last page: "With a little more trouble, I can prove that the density of
integers `n` for which `n` is a barrier for `d₀(n)` exists." He goes further, that if `αᵢ` is the
density of `n` with `max_{m<n} (m + d₀(m)) = n + i`, then every `αᵢ` exists and they sum to `1`.

[Er79d] Erdős, P., *Some unconventional problems in number theory*.
Acta Math. Acad. Sci. Hungar. (1979), 71-80. -/
@[category research solved, AMS 11]
theorem erdos_413.variants.hasPosDensity_barrier_expProd :
    { n | IsBarrier (fun m => expProd m) n }.HasPosDensity := by
  sorry

/-- Erdős believed there should be infinitely many barriers for `Ω`, the total prime multiplicity. -/
@[category research open, question, AMS 11]
theorem erdos_413.variants.bigOmega :
    { n | IsBarrier (fun m => Ω m) n }.Infinite := by
  sorry

/-- Selfridge computed that the largest `Ω`-barrier below `10^5` is `99840`. -/
@[category research solved, AMS 11]
theorem erdos_413.variants.bigOmega_largest_barrier_lt_100k :
    IsGreatest {n : ℕ | n < 10 ^ 5 ∧ IsBarrier (fun m => Ω m) n} 99840 := by
  constructor
  · refine ⟨by decide, fun m hm => ?_⟩
    change (m : ℝ) + (Ω m : ℝ) ≤ ((99840 : ℕ) : ℝ)
    rw [← Nat.cast_add, Nat.cast_le]
    -- Since 2 ^ 17 > 99840, only the last 15 predecessors need a direct check.
    by_cases hs : m ≤ 99824
    · by_cases hz : m = 0
      · simp [hz]
      have hp : 2 ^ (Ω m) ≤ m := by
        rw [cardFactors_apply]
        calc
          _ ≤ m.primeFactorsList.prod := List.pow_length_le_prod _ _ fun _ h =>
            (Nat.prime_of_mem_primeFactorsList h).two_le
          _ = m := Nat.prod_primeFactorsList hz
      by_contra! h
      have : 2 ^ 17 ≤ m :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show 17 ≤ Ω m by omega)).trans hp
      omega
    · have tail : ∀ i : Fin 15, 99825 + i.val + Ω (99825 + i.val) ≤ 99840 := by decide +kernel
      obtain ⟨i, rfl⟩ : ∃ i : Fin 15, m = 99825 + i.val := ⟨⟨m - 99825, by omega⟩, by dsimp; omega⟩
      exact tail i
  · rintro n ⟨hn, hb⟩
    by_contra! h
    -- Each larger candidate fails at one of the preceding 12 integers.
    have witnesses : ∀ i : Fin 159, ∃ j : Fin 12,
        j.val + 1 < Ω (99841 + i.val - (j.val + 1)) := by decide +kernel
    obtain ⟨i, rfl⟩ : ∃ i : Fin 159, n = 99841 + i.val := ⟨⟨n - 99841, by omega⟩, by dsimp; omega⟩
    obtain ⟨j, hj⟩ := witnesses i
    have hle := hb (99841 + i.val - (j.val + 1)) (by omega)
    dsimp only at hle
    rw [← Nat.cast_add, Nat.cast_le] at hle
    omega

set_option linter.style.formal_proof_palomar false in
/-- Does there exist some $\epsilon > 0$ such that there are infinitely many
$\epsilon$-barriers for $\omega$? Lau [La26, Theorem 1.3] gives a positive answer. -/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://github.com/synsis/CanonLeanBridge/blob/affe99b1a63317c82ee51d388142d1a00949022c/proofs/Erdos413_PartsII/Bridge_Erdos413_PartsII.lean#L79"]
theorem erdos_413.parts.ii :
    (∃ ε > (0 : ℝ), { n | IsBarrier (fun n => ε * ω n) n }.Infinite) := by
  sorry

end Erdos413
