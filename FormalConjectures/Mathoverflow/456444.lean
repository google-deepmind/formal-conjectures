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
# Mathoverflow 456444: Two conjectural series for a Dirichlet $L$-value

Zhi-Wei Sun proposed two conjectural series identities, one for
$L\left(2,\left(\frac{-3}{\cdot}\right)\right)$ and one involving harmonic numbers.

*References:*
- [mathoverflow/456444](https://mathoverflow.net/questions/456444).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow456444

/-- The constant $K=\sum_{j\ge 0}\left(\frac1{(3j+1)^2}-\frac1{(3j+2)^2}\right)$, which equals
$L\left(2,\left(\frac{-3}{\cdot}\right)\right)$. -/
noncomputable def K : ℝ :=
  ∑' j : ℕ, (1 / (3 * (j : ℝ) + 1) ^ 2 - 1 / (3 * (j : ℝ) + 2) ^ 2)

/-- The common denominator $k^3(2k-1)\binom{2k}{k}\binom{3k}{k}\binom{4k}{2k}$. -/
noncomputable def denominator (k : ℕ) : ℝ :=
  (k : ℝ) ^ 3 * (2 * (k : ℝ) - 1) * ((2 * k).choose k : ℝ) *
    ((3 * k).choose k : ℝ) * ((4 * k).choose (2 * k) : ℝ)

/-- The series
$\sum_{k\ge 1}\frac{(42k^2-27k+4)(-9)^k}{k^3(2k-1)\binom{2k}{k}\binom{3k}{k}\binom{4k}{2k}}$
converges to $-6K$. -/
@[category research open, AMS 11 33]
theorem mathoverflow_456444 :
    HasSum (fun j : ℕ =>
      let k : ℕ := j + 1
      (42 * (k : ℝ) ^ 2 - 27 * (k : ℝ) + 4) * (-9 : ℝ) ^ k / denominator k)
      (-6 * K) := by
  sorry

/-- The series
$\sum_{k\ge 1}\frac{(-9)^k\left((42k^2-27k+4)(H_{3k-1}-H_{k-1})-10k+3\right)}
{k^3(2k-1)\binom{2k}{k}\binom{3k}{k}\binom{4k}{2k}}$
converges to $-\frac{8\pi^3}{27\sqrt{3}}$. -/
@[category research open, AMS 11 33]
theorem mathoverflow_456444.variants.harmonic :
    HasSum (fun j : ℕ =>
      let k : ℕ := j + 1
      (-9 : ℝ) ^ k *
        ((42 * (k : ℝ) ^ 2 - 27 * (k : ℝ) + 4) *
          ((harmonic (3 * k - 1) : ℝ) - (harmonic (k - 1) : ℝ)) - 10 * (k : ℝ) + 3) /
        denominator k)
      (-8 * Real.pi ^ 3 / (27 * Real.sqrt 3)) := by
  sorry

end Mathoverflow456444
