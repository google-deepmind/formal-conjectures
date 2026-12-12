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
# Wolstenholme's theorem over the Gaussian integers

Kalinin shows that for a prime `p > 17` the sum `S_p` of `1 / (n + m i)` over `1 ≤ n, m ≤ p - 1`
with `p` coprime to `n² + m²` is `0` modulo `p⁴` in `ℤ[i]`, and conjectures that the analogous
sums of `k`th powers vanish modulo `p ^ m(k)`, where `m(k) = 4 - ((k - 1) mod 4)`.

*Reference:* [arxiv/2504.07978](https://arxiv.org/abs/2504.07978)
**Wolstenholme's theorem over Gaussian integers**
by *Nikita Kalinin*
-/

@[expose] public section

namespace Arxiv.«2504.07978»

open Finset GaussianInt

/-- The exponent `m(k) = 4 - ((k - 1) mod 4)` in Kalinin's conjecture. -/
def exponent (k : ℕ) : ℕ := 4 - (k - 1) % 4

/-- The sum `S_p^{(k)} = ∑ 1 / (n + m i) ^ k` over `1 ≤ n, m ≤ p - 1` with `p ∤ n² + m²`,
computed in the quotient of `ℤ[i]` by `p ^ e`, where each such `n + m i` is a unit. -/
noncomputable def powerSum (p k e : ℕ) : GaussianInt ⧸ Ideal.span {(p : GaussianInt) ^ e} :=
  ∑ n ∈ Icc 1 (p - 1), ∑ m ∈ (Icc 1 (p - 1)).filter (fun m ↦ ¬ p ∣ n ^ 2 + m ^ 2),
    Ring.inverse (Ideal.Quotient.mk _ (⟨n, m⟩ : GaussianInt)) ^ k

/-- Kalinin's conjecture: for `k ≥ 2` and a prime `p > 17`, `S_p^{(k)} ≡ 0 (mod p ^ m(k))`
in `ℤ[i]`. The case `k = 1` is Theorem 1 of the paper. -/
@[category research open, AMS 11]
theorem gaussian_wolstenholme (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : p.Prime) (hp17 : 17 < p) :
    powerSum p k (exponent k) = 0 := by
  sorry

end Arxiv.«2504.07978»
