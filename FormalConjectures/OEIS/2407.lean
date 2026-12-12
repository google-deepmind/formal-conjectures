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
# Cuban Primes

OEIS A002407 lists the primes that are differences of two consecutive positive cubes. The
sequence is conjectured to be infinite.

*References:*
- [OEIS A002407](https://oeis.org/A002407)
-/

@[expose] public section

namespace OeisA2407

/-- A natural number is in A002407 when it is prime and is the difference of two consecutive
positive cubes. The addition equality avoids truncated subtraction in `ℕ`. -/
def A (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k > 0, p + k ^ 3 = (k + 1) ^ 3

@[category test, AMS 11]
theorem a_7 : A 7 := by
  refine ⟨by norm_num, 1, by norm_num, by norm_num⟩

@[category test, AMS 11]
theorem a_19 : A 19 := by
  refine ⟨by norm_num, 2, by norm_num, by norm_num⟩

@[category test, AMS 11]
theorem a_37 : A 37 := by
  refine ⟨by norm_num, 3, by norm_num, by norm_num⟩

@[category test, AMS 11]
theorem a_61 : A 61 := by
  refine ⟨by norm_num, 4, by norm_num, by norm_num⟩

@[category test, AMS 11]
theorem a_127 : A 127 := by
  refine ⟨by norm_num, 6, by norm_num, by norm_num⟩

@[category test, AMS 11]
theorem not_a_91 : ¬ A 91 := by
  norm_num [A, Nat.prime_def_lt]

/-- Hasler's quadratic description in [A002407](https://oeis.org/A002407).
The parameter zero gives $1$, which is excluded by primality. -/
@[category API, AMS 11]
theorem a_iff_quadratic {p : ℕ} : A p ↔ p.Prime ∧ ∃ k : ℕ, p = 3 * k * (k + 1) + 1 := by
  constructor
  · rintro ⟨hp, k, _, h⟩
    exact ⟨hp, k, by linarith only [h]⟩
  · rintro ⟨hp, k, rfl⟩
    have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact hp.ne_one rfl)
    exact ⟨hp, k, hk, by ring⟩

/-- The equivalent square criterion of Somos in [A002407](https://oeis.org/A002407). -/
@[category API, AMS 11]
theorem a_iff_square {p : ℕ} : A p ↔ p.Prime ∧ ∃ s : ℕ, 4 * p = 1 + 3 * s ^ 2 := by
  rw [a_iff_quadratic]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    exact ⟨2 * k + 1, by ring⟩
  · rintro ⟨s, hs⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' s
    · have : 4 * p = 1 + 12 * k ^ 2 := by linarith only [hs]
      omega
    · exact ⟨k, by linarith only [hs]⟩

/-- The infinitude question is equivalent to primality at infinitely many inputs. -/
@[category API, AMS 11]
theorem infinite_iff_quadratic :
    {p : ℕ | A p}.Infinite ↔ {k : ℕ | (3 * k * (k + 1) + 1).Prime}.Infinite := by
  let f : ℕ → ℕ := fun k ↦ 3 * k * (k + 1) + 1
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun k ↦ by dsimp [f]; linarith
  have hs : {p : ℕ | A p} = f '' {k | (f k).Prime} := by
    ext p
    rw [Set.mem_ofPred_eq, a_iff_quadratic]
    constructor
    · rintro ⟨hp, k, rfl⟩
      exact ⟨k, hp, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hk, k, rfl⟩
  rw [hs]
  exact Set.infinite_image_iff hf.injective.injOn

/--
This sequence is believed to be infinite.
-/
@[category research open, AMS 11]
theorem conjecture : {p : ℕ | A p}.Infinite := by
  sorry

end OeisA2407
