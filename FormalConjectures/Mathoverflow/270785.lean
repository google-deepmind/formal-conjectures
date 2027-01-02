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
# Mathoverflow 270785: Truncated complementary Bell numbers and the index-$2$ property

The complementary Bell numbers $\tilde{B}_n$ are given by
$$G(x) := \sum_{n \geq 0} \tilde{B}_n \frac{x^n}{n!} = e^{1 - e^x}.$$
A series $F(x) = \sum_{n \geq 0} a_n \frac{x^n}{n!}$ has the index-$m$ property when
$a_n = 0$ if and only if $n = m$. Wilf conjectured that $G(x)$ has the index-$2$ property.
Theorem 10.1 of Amdeberhan, De Angelis and Moll leaves open the possibility of one additional
zero at an index greater than $2$.

For $r \geq 2$, define the truncated generating function
$$G_r(x) = \exp\!\left(-\left(x + \frac{x^2}{2!} + \cdots + \frac{x^r}{r!}\right)\right)
  = \sum_{n \geq 0} \tilde{B}_{n,r} \frac{x^n}{n!}.$$

Question 1. Fix $r \geq 2$. Is it true that $G_r(x)$ has the index-$2$ property?

The case $r = 2$ is known. The update on the thread notes that if every $G_r$ has the index-$2$
property, then Wilf's conjecture holds. Conversely, if Wilf's conjecture holds, then $G_r$ has
the index-$2$ property for all sufficiently large $r$.

*References:*
- [mathoverflow/270785](https://mathoverflow.net/questions/270785).
- T. Amdeberhan, V. De Angelis and V. H. Moll,
  [Theorem 10.1]
  (https://www2.tulane.edu/~vhm/papers_html/final-bell.pdf#page=20).
-/

@[expose] public section

namespace Mathoverflow270785

open PowerSeries

/-- The truncated exponential sum $x + x^2/2! + \cdots + x^r/r!$. -/
noncomputable def truncatedExpSum (r : ℕ) : ℚ⟦X⟧ :=
  ∑ i ∈ Finset.Icc 1 r, C ((1 : ℚ) / i.factorial) * X ^ i

/--
The truncated generating function
$G_r(x) = \exp(-(x + x^2/2! + \cdots + x^r/r!))$.
-/
noncomputable def truncatedComplementaryBell (r : ℕ) : ℚ⟦X⟧ :=
  (exp ℚ).subst (-truncatedExpSum r)

/--
Fix $r \geq 2$. Does $G_r(x)$ have the index-$2$ property, i.e. does the coefficient of
$x^n/n!$ in $G_r$ vanish if and only if $n = 2$?
-/
@[category research open, question, AMS 5]
theorem mathoverflow_270785 :
    ∀ r : ℕ, 2 ≤ r → ∀ n : ℕ,
      coeff n (truncatedComplementaryBell r) = 0 ↔ n = 2 := by
  sorry

end Mathoverflow270785
