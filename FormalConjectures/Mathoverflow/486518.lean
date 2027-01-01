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
# Mathoverflow 486518: A series for $\pi^{10}$ with convergence rate $1/64$

Zhi-Wei Sun conjectured a series for $\pi^{10}$ involving harmonic numbers of order six,
together with a corresponding congruence modulo $p^3$ involving Bernoulli numbers.

*References:*
- [mathoverflow/486518](https://mathoverflow.net/questions/486518).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow486518

/-- The generalized harmonic number $H_n^{(m)}=\sum_{0<j\le n}\frac1{j^m}$. -/
def H (m n : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℚ) ^ m

/-- The polynomial $P(k)=21k^3-22k^2+8k-1$. -/
def P (k : ℚ) : ℚ :=
  21 * k ^ 3 - 22 * k ^ 2 + 8 * k - 1

/-- The series
$\sum_{k=1}^\infty\frac{256^kP(k)\left(64H_{2k-1}^{(6)}-65H_{k-1}^{(6)}\right)}
{k^7\binom{2k}k^7}$ converges to $\frac{31\pi^{10}}{3780}$.
See the [merged Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/142325)
at Left to Solve. -/
@[category research solved, AMS 11 33]
theorem mathoverflow_486518 :
    HasSum (fun j : ℕ =>
      let k := j + 1
      ((256 ^ k * P k * (64 * H 6 (2 * k - 1) - 65 * H 6 (k - 1)) /
        ((k : ℚ) ^ 7 * ((2 * k).choose k : ℚ) ^ 7) : ℚ) : ℝ))
      (31 * Real.pi ^ 10 / 3780) := by
  sorry

/-- For every prime $p\ge5$, modulo $p^3$,
$$\sum_{k=0}^{p-1}\frac{\binom{2k}k^7}{256^k}(21k^3+22k^2+8k+1)
\left(64H_{2k}^{(6)}-65H_k^{(6)}\right)\equiv\frac{1488}5p^2B_{p-5},$$
where $B_m$ is the $m$-th Bernoulli number. -/
@[category research open, AMS 11]
theorem mathoverflow_486518.variants.congruence :
    ∀ p : ℕ, p.Prime → 5 ≤ p →
      padicNorm p
        ((∑ k ∈ Finset.range p,
          ((2 * k).choose k : ℚ) ^ 7 / 256 ^ k *
            (21 * (k : ℚ) ^ 3 + 22 * (k : ℚ) ^ 2 + 8 * (k : ℚ) + 1) *
            (64 * H 6 (2 * k) - 65 * H 6 k)) -
          1488 / 5 * (p : ℚ) ^ 2 * bernoulli (p - 5)) ≤ (p : ℚ) ^ (-3 : ℤ) := by
  sorry

end Mathoverflow486518
