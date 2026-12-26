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
# Mathoverflow 507600: Sun's three conjectural series involving harmonic numbers

Zhi-Wei Sun proposed three conjectural series identities involving binomial coefficients and
first- and second-order harmonic numbers. All three are formalized below.

*References:*
- [mathoverflow/507600](https://mathoverflow.net/questions/507600).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow507600

/-- The second-order harmonic number $H_n^{(2)}=\sum_{0<k\le n}1/k^2$. -/
noncomputable def harmonic2 (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2

/-- Sun's first conjectural identity:
$$\sum_{k=1}^\infty\frac{(21k-8)(2H_{3k-1}-H_{k-1})-\frac{4(27k-11)}{3(3k-1)}}
{k^3\binom{2k}{k}^3}=3\zeta(3).$$ -/
@[category research open, AMS 11 40]
theorem mathoverflow_507600 :
    HasSum (fun j : ℕ =>
      let k := j + 1
      ((21 * (k : ℝ) - 8) * (2 * (harmonic (3 * k - 1) : ℝ) - (harmonic (k - 1) : ℝ)) -
        4 * (27 * (k : ℝ) - 11) / (3 * (3 * (k : ℝ) - 1))) /
        ((k : ℝ) ^ 3 * ((2 * k).choose k : ℝ) ^ 3))
      (3 * (riemannZeta 3).re) := by
  sorry

/-- Sun's second conjectural identity:
$$\sum_{k=1}^\infty\frac{(-27)^{k-1}\left((15k-4)(9H_{3k-1}^{(2)}-5H_{k-1}^{(2)})-
\frac{18}{3k-1}\right)}{k^3\binom{2k}{k}^2\binom{3k}{k}}
=9\sum_{k=1}^\infty\frac{\left(\frac{k}{3}\right)}{k^4},$$
where $\left(\frac{k}{3}\right)$ is the Legendre symbol. -/
@[category research open, AMS 11 40]
theorem mathoverflow_507600.variants.second :
    HasSum (fun j : ℕ =>
      let k := j + 1
      (-27 : ℝ) ^ (k - 1) *
        ((15 * (k : ℝ) - 4) * (9 * harmonic2 (3 * k - 1) - 5 * harmonic2 (k - 1)) -
          18 / (3 * (k : ℝ) - 1)) /
        ((k : ℝ) ^ 3 * ((2 * k).choose k : ℝ) ^ 2 * ((3 * k).choose k : ℝ)))
      (9 * ∑' j : ℕ, (jacobiSym ((j + 1 : ℕ) : ℤ) 3 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 4) := by
  sorry

/-- Sun's third conjectural identity:
$$\sum_{k=0}^\infty\frac{\binom{2k}{k}^2\binom{4k}{2k}}{(-12288)^k}
\left((28k+3)\left(36H_{4k}^{(2)}-9H_{2k}^{(2)}-H_k^{(2)}\right)+
\frac{12}{4k+1}\right)=\frac{16\pi}{3\sqrt{3}}.$$ -/
@[category research open, AMS 11 40]
theorem mathoverflow_507600.variants.third :
    HasSum (fun k : ℕ =>
      ((2 * k).choose k : ℝ) ^ 2 * ((4 * k).choose (2 * k) : ℝ) / (-12288 : ℝ) ^ k *
        ((28 * (k : ℝ) + 3) * (36 * harmonic2 (4 * k) - 9 * harmonic2 (2 * k) -
          harmonic2 k) + 12 / (4 * (k : ℝ) + 1)))
      (16 * Real.pi / (3 * Real.sqrt 3)) := by
  sorry

end Mathoverflow507600
