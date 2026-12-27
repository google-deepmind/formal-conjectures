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
# Mathoverflow 495403: A conjectural irrational harmonic series for $\pi$

Motivated by one of Ramanujan's series for $1/\pi$, Zhi-Wei Sun proposed a conjectural series
for $\pi$ involving second-order harmonic numbers. In the comments, Deyi Chen proposed two
further conjectural series. Sun also recorded the main identity as Conjecture 4.1 in
arXiv:2506.01870.

*References:*
- [mathoverflow/495403](https://mathoverflow.net/questions/495403).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [Su25] Z.-W. Sun, [arXiv:2506.01870](https://arxiv.org/abs/2506.01870).
-/

@[expose] public section

namespace Mathoverflow495403

/-- The harmonic number of order $m$, $H_n^{(m)}=\sum_{0<j\le n}j^{-m}$. -/
noncomputable def generalizedHarmonic (m n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ) ^ m

/-- The weight $\mathcal H(k)=35H_k^{(2)}-136H_{2k}^{(2)}$. -/
noncomputable def weight (k : ℕ) : ℝ :=
  35 * generalizedHarmonic 2 k - 136 * generalizedHarmonic 2 (2 * k)

/-- The series
$\sum_{k\ge 0}\left(\left(6k(7\sqrt5+5)+5\sqrt5-1\right)\mathcal H(k)+
\frac{60(7-3\sqrt5)}{2k+1}\right)\frac{\binom{2k}{k}^3}{(12+4\sqrt5)^{4k}}$
converges to $\frac{16}{3}\pi$. -/
@[category research open, AMS 11 33]
theorem mathoverflow_495403 :
    HasSum (fun k : ℕ =>
      ((6 * (k : ℝ) * (7 * Real.sqrt 5 + 5) + 5 * Real.sqrt 5 - 1) * weight k +
        60 * (7 - 3 * Real.sqrt 5) / (2 * (k : ℝ) + 1)) *
        ((2 * k).choose k : ℝ) ^ 3 / (12 + 4 * Real.sqrt 5) ^ (4 * k))
      (16 / 3 * Real.pi) := by
  sorry

/-- The weight $A(k)=6(H_{2k}-H_k)^2-2H_{2k}^{(2)}+H_k^{(2)}$ from Deyi Chen's comments. -/
noncomputable def chenA (k : ℕ) : ℝ :=
  6 * ((harmonic (2 * k) : ℝ) - (harmonic k : ℝ)) ^ 2 -
    2 * generalizedHarmonic 2 (2 * k) + generalizedHarmonic 2 k

/-- The weight $B(k)=H_{2k}-H_k$ from Deyi Chen's comments. -/
noncomputable def chenB (k : ℕ) : ℝ :=
  (harmonic (2 * k) : ℝ) - (harmonic k : ℝ)

/-- Deyi Chen's first conjectural series:
$\sum_{k\ge 0}\left(\left(6k(7\sqrt5+5)+5\sqrt5-1\right)A(k)+12(7\sqrt5+5)B(k)\right)
\frac{\binom{2k}{k}^3}{(12+4\sqrt5)^{4k}}
=-80\pi+\frac{256(\log(12+4\sqrt5))^2}{3\pi}$. -/
@[category research open, AMS 11 33]
theorem mathoverflow_495403.variants.chenFirst :
    HasSum (fun k : ℕ =>
      ((6 * (k : ℝ) * (7 * Real.sqrt 5 + 5) + 5 * Real.sqrt 5 - 1) * chenA k +
        12 * (7 * Real.sqrt 5 + 5) * chenB k) *
        ((2 * k).choose k : ℝ) ^ 3 / (12 + 4 * Real.sqrt 5) ^ (4 * k))
      (-80 * Real.pi + 256 * Real.log (12 + 4 * Real.sqrt 5) ^ 2 / (3 * Real.pi)) := by
  sorry

/-- Deyi Chen's second conjectural series:
$\sum_{k\ge 0}\left(\left(6k(-7\sqrt5+5)-5\sqrt5-1\right)A(k)+12(-7\sqrt5+5)B(k)\right)
\frac{\binom{2k}{k}^3}{(12-4\sqrt5)^{4k}}
=\frac{80\pi}{3}-\frac{256(\log(12-4\sqrt5))^2}{\pi}$. -/
@[category research open, AMS 11 33]
theorem mathoverflow_495403.variants.chenSecond :
    HasSum (fun k : ℕ =>
      ((6 * (k : ℝ) * (-7 * Real.sqrt 5 + 5) - 5 * Real.sqrt 5 - 1) * chenA k +
        12 * (-7 * Real.sqrt 5 + 5) * chenB k) *
        ((2 * k).choose k : ℝ) ^ 3 / (12 - 4 * Real.sqrt 5) ^ (4 * k))
      (80 * Real.pi / 3 - 256 * Real.log (12 - 4 * Real.sqrt 5) ^ 2 / Real.pi) := by
  sorry

end Mathoverflow495403
