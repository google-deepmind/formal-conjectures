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
# Mathoverflow 495096: Two conjectural series for $1/\pi$ involving Apéry numbers

Zhi-Wei Sun proposed two conjectural series for $1/\pi$ involving the Apéry numbers
$A_n=\sum_{k=0}^n\binom nk^2\binom{n+k}k^2$.

*References:*
- [mathoverflow/495096](https://mathoverflow.net/questions/495096).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow495096

/-- The Apéry number $A_n=\sum_{k=0}^n\binom nk^2\binom{n+k}k^2$. -/
def apery (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * ((n + k).choose k) ^ 2

/-- The series
$\sum_{k\ge0}(6\sqrt{11}(2k+1)-13)\frac{(-1)^kA_k}{(199+60\sqrt{11})^k}$
converges to $\frac{10+3\sqrt{11}}{\pi}$. -/
@[category research open, AMS 11 33]
theorem mathoverflow_495096 :
    HasSum (fun k : ℕ =>
      (6 * Real.sqrt 11 * (2 * (k : ℝ) + 1) - 13) * (-1 : ℝ) ^ k * (apery k : ℝ) /
        (199 + 60 * Real.sqrt 11) ^ k)
      ((10 + 3 * Real.sqrt 11) / Real.pi) := by
  sorry

/-- The series
$\sum_{k\ge0}(38\sqrt{3}(2k+1)-49)\frac{(-1)^kA_k}{(1351+780\sqrt{3})^k}$
converges to $\frac{26+15\sqrt{3}}{\pi}$. -/
@[category research open, AMS 11 33]
theorem mathoverflow_495096.variants.sqrt_three :
    HasSum (fun k : ℕ =>
      (38 * Real.sqrt 3 * (2 * (k : ℝ) + 1) - 49) * (-1 : ℝ) ^ k * (apery k : ℝ) /
        (1351 + 780 * Real.sqrt 3) ^ k)
      ((26 + 15 * Real.sqrt 3) / Real.pi) := by
  sorry

end Mathoverflow495096
