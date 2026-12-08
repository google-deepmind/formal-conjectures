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
# Erdős Problem 517

*References:*
 - [erdosproblems.com/517](https://www.erdosproblems.com/517)
 - [Bi28] Biernacki, Miécislas, Sur les équations algébriques contenant des paramétres arbitraires.
    (1928), 145.
 - [Son70] L. R. Sons, *An Analogue of a Theorem of W. H. J. Fuchs on Gap Series*,
    Proc. London Math. Soc. (3) 21 (1970), 525–539, Corollary 5.
    [DOI: 10.1112/plms/s3-21.3.525](https://doi.org/10.1112/plms/s3-21.3.525)
-/

@[expose] public section

open Set Filter Topology

namespace Erdos517

/-- If `f(z) = ∑ aₖzⁿₖ` is an entire function (with `aₖ ≠ 0` for all `k`) such that `nₖ / k → ∞`,
is it true that `f` assumes every value infinitely often? -/
@[category research open, question, AMS 30]
theorem erdos_517 : ∀ {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFabryGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (z : ℂ),
    {x : ℂ | f x = z}.Infinite := by
  sorry

/-- If `f(z) = ∑ aₖzⁿₖ` is an entire function (with `aₖ ≠ 0` for all `k`) such that `∑ 1 / nₖ < ∞`,
then `f` assumes every value infinitely often. This theorem is proved in [Bi28]. -/
@[category research solved, AMS 30]
theorem erdos_517.variants.fejer {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFejerGaps n) {a : ℕ → ℂ}
    (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (z : ℂ) :
    {x : ℂ | f x = z}.Infinite := by
  sorry

/-- For a Fabry gap series of finite lower order, every complex value is assumed infinitely often.
The lower-order hypothesis is expressed by the bound $|f(w)| \leq \exp(r^\rho)$ on $|w| = r$
for arbitrarily large radii $r$, for some $\rho > 0$.
This follows from the absence of finite deficient values in [Son70, Corollary 5]. -/
@[category research solved, AMS 30]
theorem erdos_517.variants.finite_lower_order {f : ℂ → ℂ} {n : ℕ → ℕ} (hn : HasFabryGaps n)
    {a : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z))
    (hlower : ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℝ, ∃ r : ℝ,
      1 ≤ r ∧ R ≤ r ∧ ∀ w : ℂ, ‖w‖ = r → ‖f w‖ ≤ Real.exp (r ^ ρ)) (z : ℂ) :
    {x : ℂ | f x = z}.Infinite := by
  sorry

end Erdos517
