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
# Mathoverflow 491811: Further congruences for polynomials generalizing Apéry numbers

Zhi-Wei Sun introduced the polynomials
$a_n(x)=\sum_{i,j=0}^n\binom ni^2\binom nj^2\binom{i+j}ix^{i+j}$ and conjectured congruences
for sums involving $a_n(-1)$, $a_n(2)$ and $a_n(-4)$.

*References:*
- [mathoverflow/491811](https://mathoverflow.net/questions/491811).
- [arXiv:2505.02767](https://arxiv.org/abs/2505.02767), Conjecture 4.2.
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow491811

/-- The value $a_n(x)=\sum_{i,j=0}^n\binom ni^2\binom nj^2\binom{i+j}ix^{i+j}$. -/
def a (n : ℕ) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    ((n.choose i : ℤ) ^ 2 * (n.choose j : ℤ) ^ 2 * ((i + j).choose i : ℤ) * x ^ (i + j))

/-- Congruence of $p$-integral rational numbers: $u\equiv v\pmod{p^e}$ means that
$|u-v|_p\le p^{-e}$. -/
noncomputable def Cong (p e : ℕ) (u v : ℚ) : Prop :=
  padicNorm p (u - v) ≤ (p : ℚ) ^ (-(e : ℤ))

/-- The sum $\sum_{k=0}^{m-1}a_k(x)/d^k$. -/
def S (x d : ℤ) (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range m, (a k x : ℚ) / (d : ℚ) ^ k

/-- The weighted sum $\sum_{k=0}^{m-1}(uk+v)a_k(x)/d^k$. -/
def W (u v x d : ℤ) (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range m, ((u * k + v : ℤ) : ℚ) * (a k x : ℚ) / (d : ℚ) ^ k

/-- Conjecture 1. Let $p>3$ be a prime and $S=\sum_{k=0}^{p-1}a_k(-1)/(-3)^k$.
Modulo $p^2$, $S\equiv4x^2-2p$ if $p=x^2+y^2$ with $3\nmid x$ and $3\mid y$;
$S\equiv4xy$ if $p=x^2+y^2$ with $x\equiv y\not\equiv0\pmod3$; and
$S\equiv0$ if $p\equiv3\pmod4$. -/
@[category research open, AMS 11]
theorem mathoverflow_491811 :
    ∀ p : ℕ, p.Prime → 3 < p →
      (∀ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2 → ¬ (3 : ℤ) ∣ x → (3 : ℤ) ∣ y →
        Cong p 2 (S (-1) (-3) p) (4 * x ^ 2 - 2 * p)) ∧
      (∀ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2 → Int.ModEq 3 x y → ¬ (3 : ℤ) ∣ y →
        Cong p 2 (S (-1) (-3) p) (4 * x * y)) ∧
      (p % 4 = 3 → Cong p 2 (S (-1) (-3) p) 0) := by
  sorry

/-- For every prime $p>3$,
$\sum_{k=0}^{p-1}(28k+17)a_k(-1)/(-3)^k\equiv p\left(11+6\left(\frac p3\right)\right)\pmod{p^2}$.
Moreover, if $p\equiv1\pmod3$, then for every positive integer $n$,
$\frac1{(pn)^2}\left(W(pn)-pW(n)\right)\in\mathbb Z_p$, where
$W(m)=\sum_{k=0}^{m-1}(28k+17)a_k(-1)/(-3)^k$. -/
@[category research open, AMS 11]
theorem mathoverflow_491811.variants.weighted_neg_one :
    ∀ p : ℕ, p.Prime → 3 < p →
      Cong p 2 (W 28 17 (-1) (-3) p) (p * (11 + 6 * jacobiSym p 3)) ∧
      (p % 3 = 1 → ∀ n : ℕ, 0 < n →
        padicNorm p ((W 28 17 (-1) (-3) (p * n) - p * W 28 17 (-1) (-3) n) /
          ((p : ℚ) * n) ^ 2) ≤ 1) := by
  sorry

/-- Conjecture 2. Let $p>3$ be a prime and $S=\sum_{k=0}^{p-1}a_k(2)/9^k$.
Modulo $p^2$, the value of $S$ is determined by the Legendre symbols
$\left(\frac{-1}p\right)$, $\left(\frac p3\right)$ and $\left(\frac p7\right)$ and by
representations of $p$ or $2p$ by $x^2+21y^2$ or $3x^2+7y^2$.
Moreover, for every positive integer $n$,
$\frac1{(pn)^2}\left(W(pn)-pW(n)\right)\in\mathbb Z_p$, where
$W(m)=\sum_{k=0}^{m-1}(7k+3)a_k(2)/9^k$. -/
@[category research open, AMS 11]
theorem mathoverflow_491811.variants.two :
    ∀ p : ℕ, p.Prime → 3 < p →
      (∀ x y : ℤ, jacobiSym (-1) p = 1 → jacobiSym p 3 = 1 → jacobiSym p 7 = 1 →
        (p : ℤ) = x ^ 2 + 21 * y ^ 2 →
        Cong p 2 (S 2 9 p) (4 * x ^ 2 - 2 * p)) ∧
      (∀ x y : ℤ, jacobiSym p 7 = 1 → jacobiSym (-1) p = -1 → jacobiSym p 3 = -1 →
        2 * (p : ℤ) = x ^ 2 + 21 * y ^ 2 →
        Cong p 2 (S 2 9 p) (2 * x ^ 2 - 2 * p)) ∧
      (∀ x y : ℤ, jacobiSym p 3 = 1 → jacobiSym (-1) p = -1 → jacobiSym p 7 = -1 →
        (p : ℤ) = 3 * x ^ 2 + 7 * y ^ 2 →
        Cong p 2 (S 2 9 p) (12 * x ^ 2 - 2 * p)) ∧
      (∀ x y : ℤ, jacobiSym (-1) p = 1 → jacobiSym p 3 = -1 → jacobiSym p 7 = -1 →
        2 * (p : ℤ) = 3 * x ^ 2 + 7 * y ^ 2 →
        Cong p 2 (S 2 9 p) (6 * x ^ 2 - 2 * p)) ∧
      (jacobiSym (-21) p = -1 → Cong p 2 (S 2 9 p) 0) ∧
      (∀ n : ℕ, 0 < n →
        padicNorm p ((W 7 3 2 9 (p * n) - p * W 7 3 2 9 n) / ((p : ℚ) * n) ^ 2) ≤ 1) := by
  sorry

/-- Conjecture 3. Let $p>3$ be a prime and $S=\sum_{k=0}^{p-1}a_k(-4)/9^k$.
Modulo $p^2$, the value of $S$ is determined by the Legendre symbols
$\left(\frac{-1}p\right)$, $\left(\frac p3\right)$ and $\left(\frac p{11}\right)$ and by
representations of $p$ or $2p$ by $x^2+33y^2$ or $3x^2+11y^2$.
Moreover, if $p\ne11$, then for every positive integer $n$,
$\frac1{(pn)^2}\left(W(pn)-p\left(\frac{33}p\right)W(n)\right)\in\mathbb Z_p$, where
$W(m)=\sum_{k=0}^{m-1}(8k+5)a_k(-4)/9^k$. -/
@[category research open, AMS 11]
theorem mathoverflow_491811.variants.neg_four :
    ∀ p : ℕ, p.Prime → 3 < p →
      (∀ x y : ℤ, jacobiSym (-1) p = 1 → jacobiSym p 3 = 1 → jacobiSym p 11 = 1 →
        (p : ℤ) = x ^ 2 + 33 * y ^ 2 →
        Cong p 2 (S (-4) 9 p) (4 * x ^ 2 - 2 * p)) ∧
      (∀ x y : ℤ, jacobiSym (-1) p = 1 → jacobiSym p 3 = -1 → jacobiSym p 11 = -1 →
        2 * (p : ℤ) = x ^ 2 + 33 * y ^ 2 →
        Cong p 2 (S (-4) 9 p) (2 * x ^ 2 - 2 * p)) ∧
      (∀ x y : ℤ, jacobiSym p 11 = 1 → jacobiSym (-1) p = -1 → jacobiSym p 3 = -1 →
        (p : ℤ) = 3 * x ^ 2 + 11 * y ^ 2 →
        Cong p 2 (S (-4) 9 p) (12 * x ^ 2 - 2 * p)) ∧
      (∀ x y : ℤ, jacobiSym p 3 = 1 → jacobiSym (-1) p = -1 → jacobiSym p 11 = -1 →
        2 * (p : ℤ) = 3 * x ^ 2 + 11 * y ^ 2 →
        Cong p 2 (S (-4) 9 p) (6 * x ^ 2 - 2 * p)) ∧
      (jacobiSym (-33) p = -1 → Cong p 2 (S (-4) 9 p) 0) ∧
      (p ≠ 11 → ∀ n : ℕ, 0 < n →
        padicNorm p ((W 8 5 (-4) 9 (p * n) - p * jacobiSym 33 p * W 8 5 (-4) 9 n) /
          ((p : ℚ) * n) ^ 2) ≤ 1) := by
  sorry

end Mathoverflow491811
