/-
Copyright 2027 The Formal Conjectures Authors.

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
# Lacunarity of Han-Nekrasov-Okounkov q-series

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Katherine Gallagher, Lucia Li, and Katja Vassilev.
Origin: [Emory University REU in Number Theory
2018](https://uva.theopenscholar.com/ken-ono/reus-archive-2018).
Reference: K. Gallagher, L. Li, and K. Vassilev, *Lacunarity of Han-Nekrasov-Okounkov
q-series*, preprint (2018); arXiv:1807.04576v2.
-/

@[expose] public section

noncomputable section

open Filter
open scoped PowerSeries.WithPiTopology Topology

namespace REUF2F.Gallagher2020Lacunarity
open Finset

/-- The ordinary-`q` series of `F_{4,5,c}`, including its initial shift (equation (1.6)). -/
def hanSeries (c : PNat) : PowerSeries ℚ :=
  let e : PowerSeries ℚ :=
    tprod fun n : ℕ ↦ 1 - PowerSeries.X ^ (n + 1)
  PowerSeries.X ^ (4 * (c : ℕ) + 15) *
    (PowerSeries.expand 96 (by decide) e) ^ 4 *
    PowerSeries.expand (96 * (c : ℕ)) (Nat.mul_ne_zero (by decide) c.ne_zero) e *
    (PowerSeries.expand 24 (by decide) e)⁻¹

/-- **Unnumbered conjecture** (Section 4). All three exceptional series are lacunary: their zero
ordinary-`q` coefficients have natural density one. -/
@[category research open, AMS 11]
theorem lacunarity (c : PNat) (hc : (c : ℕ) = 3 ∨ (c : ℕ) = 5 ∨ (c : ℕ) = 11) :
    Tendsto (fun N : ℕ ↦
      #{n ∈ Finset.range N | PowerSeries.coeff n (hanSeries c) = 0} /
        (N : ℝ)) atTop (𝓝 (1 : ℝ)) := by
  sorry

end REUF2F.Gallagher2020Lacunarity
