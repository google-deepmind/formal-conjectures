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
# Greedy three-term-progression-free rows

For each row index $m$, the sequence starts with $1$ and a second term
$1 + 3^{k}$ or $1 + 2 \cdot 3^{k}$. Each later term is the least integer greater
than the previous term that forms no three-term arithmetic progression with
two earlier terms. The sequence $a$ reads these rows by antidiagonals.

*References:*
- [A093682](https://oeis.org/A093682)
- [Ralf Stephan, *Prove or Disprove. 100 Conjectures from the OEIS*,
  conjecture 65](https://arxiv.org/abs/math/0409509)
-/

@[expose] public section

namespace OeisA93682

/-- Second term of row $m$: $1 + 3^{m/2}$ if $m$ is even, and $1 + 2 \cdot 3^{\lfloor m/2 \rfloor}$
if $m$ is odd. These are the seeds $1 + 3^k$ and $1 + 2 \cdot 3^k$ in increasing order. -/
def secondTerm (m : ℕ) : ℕ :=
  1 + 3 ^ (m / 2) * (1 + m % 2)

/-- `z` forms no three-term arithmetic progression with a pair of terms from `xs`. -/
def avoidsThreeAP (xs : List ℕ) (z : ℕ) : Bool :=
  xs.all fun x => xs.all fun y => x + z != 2 * y

/-- Least integer greater than the last term of `xs` that keeps the list free of
three-term arithmetic progressions. The list is stored in reverse. -/
def nextAfter (xs : List ℕ) : ℕ :=
  let m := xs.headD 0
  match (List.range (m + 1)).find? fun i => avoidsThreeAP xs (m + 1 + i) with
  | some i => m + 1 + i
  | none => 2 * m + 1

/-- Reverse of the first `steps + 2` terms of row `m`, starting from $1$ and `secondTerm m`. -/
def revFromSecond (m : ℕ) : ℕ → List ℕ
  | 0 => [secondTerm m, 1]
  | steps + 1 =>
    let xs := revFromSecond m steps
    nextAfter xs :: xs

/-- Reverse of the first `n` terms of row `m`. -/
def revTerms (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => revFromSecond m n

/-- The $n$-th term of row $m$, for $n \ge 1$. The value at $0$ is $0$. -/
def row (m n : ℕ) : ℕ :=
  (revTerms m n).headD 0

/-- Index of the antidiagonal containing `n`. -/
def antidiagonalIndex (n : ℕ) : ℕ :=
  (List.range (n + 1)).findIdx fun c => Nat.blt n (((c + 1) * (c + 2)) / 2)

/-- Triangular number $c(c+1)/2$. -/
def triangularNumber (c : ℕ) : ℕ :=
  c * (c + 1) / 2

/-- The array of rows, read by antidiagonals. -/
def a (n : ℕ) : ℕ :=
  let c := antidiagonalIndex n
  let k := n - triangularNumber c
  row k (c - k + 1)

@[category test, AMS 5 11]
theorem a_0 : a 0 = 1 := by
  decide

@[category test, AMS 5 11]
theorem a_1 : a 1 = 2 := by
  decide

@[category test, AMS 5 11]
theorem a_2 : a 2 = 1 := by
  decide

@[category test, AMS 5 11]
theorem a_3 : a 3 = 4 := by
  decide

@[category test, AMS 5 11]
theorem a_4 : a 4 = 3 := by
  decide

@[category test, AMS 5 11]
theorem a_5 : a 5 = 1 := by
  decide

@[category test, AMS 5 11]
theorem a_6 : a 6 = 5 := by
  decide

@[category test, AMS 5 11]
theorem a_10 : a 10 = 10 := by
  decide

/-- Exponent of $2$ in a positive integer. -/
def twoAdic (n : ℕ) : ℕ :=
  (List.range n).findIdx fun i => Nat.mod (Nat.div n (2 ^ i)) 2 == 1

/-- On the row with second term $7$, the integer difference of the row term and
$\sum_{k=1}^{n-1}(3^{v_2(k)}+1)/2$ is $1,6,5,6,2,6,5,7$ for $1 \le n \le 8$. -/
@[category test, AMS 5 11]
theorem row_3_correction :
    (List.range 8).map (fun i =>
      (row 3 (i + 1) : ℤ) -
        (∑ k ∈ Finset.Icc 1 i, (3 ^ twoAdic k + 1) / 2 : ℤ)) =
      ([1, 6, 5, 6, 2, 6, 5, 7] : List ℤ) := by
  decide

/--
OEIS states the formula

> T(m, n) = (Sum_{k=1..n-1} (3^ A007814(k) + 1)/2) + f(n), with f(n) a
> P-periodic function, where P <= 2^floor((m+3)/2) (conjectured and checked up to m=13, n=1000).

Here $n \ge 1$, and $\mathrm{A007814}(k)$ is the $2$-adic valuation of the summation index.
The index $m$ enumerates the seeds $1 + 3^k$ and $1 + 2 \cdot 3^k$.
The correction $f$ is integer-valued: it is the signed difference of the row term and
that partial sum.
-/
@[category research open, AMS 5 11]
theorem conjecture (m : ℕ) :
    ∃ P, 0 < P ∧ P ≤ 2 ^ ((m + 3) / 2) ∧
      ∃ f : ℕ → ℤ, Function.Periodic f P ∧
        ∀ n, 0 < n →
          f n =
            (row m n : ℤ) -
              (∑ k ∈ Finset.Icc 1 (n - 1), (3 ^ padicValNat 2 k + 1) / 2 : ℤ) := by
  sorry

end OeisA93682
