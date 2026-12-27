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
# Mathoverflow 452857: A binary-recursive sequence summing to A343685

The question defines a rational sequence $b(n)$ by recursion on the binary expansion of $n$ and
conjectures that $n!\sum_{j=0}^{2^n-1}b(j)=a(n)$, where $a(n)$ is OEIS A343685.

*References:*
- [mathoverflow/452857](https://mathoverflow.net/questions/452857).
- [OEIS A343685](https://oeis.org/A343685).
- [OEIS A025480](https://oeis.org/A025480).
-/

@[expose] public section

namespace Mathoverflow452857

/-- OEIS A343685: $a(0)=1$ and
$a(n)=2na(n-1)+\sum_{j=0}^{n-1}\binom nj(n-j-1)!a(j)$ for $n>0$. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * (n + 1) * a n +
      ∑ j : Fin (n + 1), (n + 1).choose j * (n - j).factorial * a j

/-- The binary weight $\operatorname{wt}(n)$, the number of ones in the binary expansion of $n$. -/
def wt (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

/-- OEIS A025480: $f(0)=0$, $f(2n)=n$ and $f(2n+1)=f(n)$. -/
def f (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n % 2 = 1 then f (n / 2)
  else n / 2
termination_by n
decreasing_by omega

/-- The iterated function $g(n,0)=n$ and $g(n,m)=f(g(n,m-1)-1)$. -/
def g (n : ℕ) : ℕ → ℕ
  | 0 => n
  | m + 1 => f (g n m - 1)

/-- The function $f$ at most halves its argument. -/
@[category API, AMS 11]
lemma f_le (n : ℕ) : f n ≤ n / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [f]
    split_ifs with h0 h1
    · omega
    · have := ih (n / 2) (by omega)
      omega
    · omega

/-- For positive $n$ and $m$, the value $g(n,m)$ is strictly smaller than $n$. -/
@[category API, AMS 11]
lemma g_lt (n m : ℕ) (hn : n ≠ 0) (hm : 1 ≤ m) : g n m < n := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [g]
    have := f_le (g n m - 1)
    cases m with
    | zero =>
      simp only [g] at *
      omega
    | succ m =>
      have := ih (by omega)
      omega

/-- The sequence $b(0)=1$ and
$b(n)=b(\lfloor n/2\rfloor)+\sum_{j=1}^{\operatorname{wt}(n)}\frac{(-1)^{j-1}}{j}b(g(n,j))$
for $n>0$. -/
def b (n : ℕ) : ℚ :=
  if _hn : n = 0 then 1 else
    b (n / 2) + ∑ j : Fin (wt n),
      (-1 : ℚ) ^ (j : ℕ) / ((j : ℕ) + 1 : ℚ) * b (g n ((j : ℕ) + 1))
termination_by n
decreasing_by
  · omega
  · exact g_lt n _ _hn (by omega)

/-- For every $n\ge0$, $n!\sum_{j=0}^{2^n-1}b(j)=a(n)$. -/
@[category research open, AMS 5 11]
theorem mathoverflow_452857 :
    ∀ n : ℕ, (n.factorial : ℚ) * ∑ j ∈ Finset.range (2 ^ n), b j = (a n : ℚ) := by
  sorry

end Mathoverflow452857
