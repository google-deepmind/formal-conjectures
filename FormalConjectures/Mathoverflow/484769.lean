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
# Mathoverflow 484769: Infinitely many additive triples for a recursively defined polynomial map

Define polynomials $f_n\in\mathbb{Z}[x]$ for positive integers $n$ by
$$f_n(x)=\prod_{p\mid n}f_p(x)^{v_p(n)},\qquad
f_2(x)=x,\qquad f_p(x)=1+f_{p-1}(x)\quad(p>2\text{ prime}).$$
In particular $f_1(x)=1$ and $f_n(2)=n$. The source derives a conditional inequality related
to the $abc$ conjecture and asks whether there are infinitely many triples $(a,b,a+b)$ of
positive integers with $a+b$ not prime, $\gcd(a,b)=1$, nonzero Wronskian
$f_a'f_b-f_b'f_a$, and $f_a+f_b=f_{a+b}$.

*References:*
- [mathoverflow/484769](https://mathoverflow.net/questions/484769).
- Asked by [*Orges Leka*](https://mathoverflow.net/users/165920/orges-leka).
-/

@[expose] public section

namespace Mathoverflow484769

open Polynomial

/-- The recursively defined polynomials $f_n$. The value at $n=0$ is unused. -/
noncomputable def f (n : ℕ) : ℤ[X] :=
  ∏ p ∈ n.primeFactors.attach,
    (if p.1 = 2 then X else 1 + f (p.1 - 1)) ^ n.factorization p.1
termination_by n
decreasing_by
  have hp := Nat.mem_primeFactors.mp p.2
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hp.2.2) hp.2.1
  have := hp.1.two_le
  omega

/-- The Wronskian $f_a' f_b-f_b' f_a$. -/
noncomputable def W (a b : ℕ) : ℤ[X] :=
  derivative (f a) * f b - derivative (f b) * f a

/-- Are there infinitely many pairs of positive integers $(a,b)$ such that $a+b$ is not prime,
$\gcd(a,b)=1$, the Wronskian $W(a,b)=f_a'f_b-f_b'f_a$ is nonzero at $x=2$, and
$f_a+f_b=f_{a+b}$? This is the condition used by the source, which writes $a'=f_a'(2)$ and
$b'=f_b'(2)$ in $W(a,b)=a'b-b'a$. -/
@[category research open, question, AMS 11]
theorem mathoverflow_484769 :
    {t : ℕ × ℕ | 0 < t.1 ∧ 0 < t.2 ∧ ¬ (t.1 + t.2).Prime ∧
      Nat.Coprime t.1 t.2 ∧ (W t.1 t.2).eval 2 ≠ 0 ∧
      f t.1 + f t.2 = f (t.1 + t.2)}.Infinite := by
  sorry

/-- A weaker variant in which the Wronskian polynomial $W(a,b)$ is only required to be nonzero
as a polynomial, rather than nonzero at $x=2$. -/
@[category research open, question, AMS 11]
theorem mathoverflow_484769.variants.polynomial_nonzero :
    {t : ℕ × ℕ | 0 < t.1 ∧ 0 < t.2 ∧ ¬ (t.1 + t.2).Prime ∧
      Nat.Coprime t.1 t.2 ∧ W t.1 t.2 ≠ 0 ∧
      f t.1 + f t.2 = f (t.1 + t.2)}.Infinite := by
  sorry

end Mathoverflow484769
