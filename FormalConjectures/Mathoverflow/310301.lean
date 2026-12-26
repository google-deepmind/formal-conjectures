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
# Mathoverflow 310301: A determinant problem for primes congruent to $1$ modulo $4$

Let $p$ be an odd prime and let $A_p=[a_{ij}]_{1\le i,j\le(p-1)/2}$, where
$a_{1j}=\left(\frac{j}{p}\right)$ and $a_{ij}=\left(\frac{i^2+j^2}{p}\right)$ for $i>1$,
with $\left(\frac{\cdot}{p}\right)$ the Legendre symbol. Zhi-Wei Sun asked whether
$-\det A_p$ is always an odd square when $p\equiv 1\pmod 4$.

*References:*
- [mathoverflow/310301](https://mathoverflow.net/questions/310301).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [mathoverflow/310192](https://mathoverflow.net/questions/310192), the preceding question.
-/

@[expose] public section

namespace Mathoverflow310301

/-- The matrix $A_p$ indexed by $1\le i,j\le(p-1)/2$, with first row
$\left(\frac{j}{p}\right)$ and remaining entries $\left(\frac{i^2+j^2}{p}\right)$. -/
def legendreMatrix (p : ℕ) [Fact p.Prime] :
    Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℤ :=
  fun i j =>
    if i.val = 0 then legendreSym p ((j.val : ℤ) + 1)
    else legendreSym p (((i.val : ℤ) + 1) ^ 2 + ((j.val : ℤ) + 1) ^ 2)

/-- For every prime $p\equiv 1\pmod 4$, is $-\det A_p$ the square of an odd integer? -/
@[category research open, question, AMS 11 15]
theorem mathoverflow_310301 :
    ∀ (p : ℕ) (hp : p.Prime), p % 4 = 1 →
      letI : Fact p.Prime := ⟨hp⟩
      ∃ k : ℤ, Odd k ∧ -(legendreMatrix p).det = k ^ 2 := by
  sorry

end Mathoverflow310301
