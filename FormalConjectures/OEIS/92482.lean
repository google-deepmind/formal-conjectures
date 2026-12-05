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
# Greedy extension of the arithmetic progression $1,2,3$

After the initial terms $1,2,3$, each term is the least integer greater than the previous
term that forms no three-term arithmetic progression with two earlier terms.

*References:*
- [A092482](https://oeis.org/A092482)
- [R. Stephan, *Prove or Disprove. 100 Conjectures from the OEIS*, problem 66](
  https://arxiv.org/abs/math/0409509)
- [N. Patel, proof of the closed form](https://patel.codes/words/proving_a092482_closed_form.html)
-/

@[expose] public section

namespace OeisA92482

/-- The first $n+3$ terms in reverse order. If the largest term is $m$, then $2m+1$ is
always admissible, since the middle term of any new progression would exceed $m$. -/
def revPrefix : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | n + 1 =>
    let xs := revPrefix n
    let m := xs.headD 0
    let next := ((List.range m).map (m + 1 + ·)).find? fun z =>
      xs.all fun x => xs.all fun y => x + z != 2 * y
    next.getD (2 * m + 1) :: xs

/-- The greedy sequence with seed $1,2,3$, indexed from $1$ and extended by $a(0)=0$. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => (revPrefix n).headD 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 6 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 7 := by decide

@[category test, AMS 11]
theorem a_6 : a 6 = 14 := by decide

/-- OEIS gives Stephan's formula as follows:
> For n > 2, a(n+2) = 1 + 2^floor(log_2(n)) + Sum_{k=1..n} (3^A007814(k) + 1)/2
> = 1 + A053644(n) + A005836(n) (conjectured and checked up to n=512).

Here $A007814(k)=v_2(k)$. With the one-based indexing of A005836, the sum equals
$A005836(n+1)$, so the quoted $A005836(n)$ is off by one. The sum also gives $a(3)=3$ and
$a(4)=6$, so we include $n=1,2$. -/
@[category research solved, AMS 5 11]
theorem conjecture (n : ℕ) (hn : 1 ≤ n) :
    a (n + 2) = 1 + 2 ^ Nat.log 2 n + ∑ k ∈ Finset.Icc 1 n, (3 ^ padicValNat 2 k + 1) / 2 := by
  sorry

end OeisA92482
