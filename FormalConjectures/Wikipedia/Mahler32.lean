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
# Mahler's 3/2 Problem

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Mahler%27s_3/2_problem)
-/

@[expose] public section

namespace Mahler32

/-- For a real number `α`, define `Ω(α)` as
$$
\Omega (\alpha )=\inf _{\theta > 0}\left({\limsup _{n\rightarrow \infty }\left\lbrace
{\theta \alpha ^{n}}\right\rbrace -\liminf _{n\rightarrow \infty }\left\lbrace {\theta \alpha ^{n}}\right\rbrace }\right).
$$
-/
noncomputable def Ω (α : ℝ) : ℝ :=
  sInf {Filter.atTop.limsup (fun n ↦ Int.fract (θ * α ^ n))
    - Filter.atTop.liminf (fun n ↦ Int.fract (θ * α ^ n)) | (θ : ℝ) (_ : 0 < θ)}

/-- The **Mahler Conjecture** states that there are no Z-numbers. -/
@[category research open, AMS 11]
theorem mahler_conjecture (x : ℝ) (hx : IsZNumber x) : False := by
  sorry

/-- Mahler's conjecture would follow if `Ω(3/2)` exceeded `1/2`: a Z-number `x` has all
fractional parts `{x (3/2)^n}` below `1/2`, so `Ω(3/2) ≤ 1/2`. -/
@[category textbook, AMS 11]
theorem mahler_conjecture.variants.consequence (H : 1 / 2 < Ω (3 / 2)) :
    type_of% mahler_conjecture := by
  intro x hx
  set u : ℕ → ℝ := fun n ↦ Int.fract (x * (3 / 2 : ℝ) ^ n) with hu
  have hle : ∀ θ : ℝ, Filter.atTop.IsBoundedUnder (· ≤ ·)
      fun n : ℕ ↦ Int.fract (θ * (3 / 2 : ℝ) ^ n) :=
    fun θ ↦ Filter.isBoundedUnder_of ⟨1, fun n ↦ (Int.fract_lt_one _).le⟩
  have hge : ∀ θ : ℝ, Filter.atTop.IsBoundedUnder (· ≥ ·)
      fun n : ℕ ↦ Int.fract (θ * (3 / 2 : ℝ) ^ n) :=
    fun θ ↦ Filter.isBoundedUnder_of ⟨0, fun n ↦ Int.fract_nonneg _⟩
  -- `Ω (3 / 2)` is at most the oscillation of the fractional parts for `θ = x`.
  have hΩ : Ω (3 / 2) ≤ Filter.atTop.limsup u - Filter.atTop.liminf u :=
    csInf_le ⟨0, by
      rintro _ ⟨θ, _, rfl⟩
      exact sub_nonneg.mpr (Filter.liminf_le_limsup (hle θ) (hge θ))⟩ ⟨x, hx.1, rfl⟩
  -- For a Z-number these fractional parts lie in `[0, 1/2)` from `n = 1` on.
  have h1 : Filter.atTop.limsup u ≤ 1 / 2 :=
    Filter.limsup_le_of_le (hge x).isCoboundedUnder_le
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (hx.2 n hn).le⟩)
  have h2 : 0 ≤ Filter.atTop.liminf u :=
    Filter.le_liminf_of_le (hle x).isCoboundedUnder_ge
      (Filter.Eventually.of_forall fun n ↦ Int.fract_nonneg _)
  linarith

set_option linter.style.formal_proof_palomar false in
/-- Flatto, Lagarias and Pollington proved that for all rational `p/q > 1` in lowest terms with
`q ≥ 2`, we have `Ω(p/q) ≥ 1/p`: for every `θ > 0`, the limit points of `{θ (p/q)^n}` are not
contained in any interval of length less than `1/p`. -/
@[category research solved, AMS 11,
  formal_proof using lean4 at "https://github.com/synsis/CanonLeanBridge/blob/04beaac19d26e8081edb51dcddf804e3e27bcd08/proofs/Mahler32_FLP/Bridge_Mahler32_FLP.lean"]
theorem mahler_conjecture.variants.flatto_lagarias_pollington (p q : ℕ) (hq : 1 < q)
    (hpq : p.Coprime q) (hpq' : q < p) : 1 / p ≤ Ω (p / q) := by
  sorry

end Mahler32
