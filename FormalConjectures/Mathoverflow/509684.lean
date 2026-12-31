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
# Mathoverflow 509684: Infinitely many composite Weiming numbers

Let $f(n)$ be the number of integers $k$ with $0\le k\le n$ such that $n$ divides
$\binom{n}{k}$. A positive integer $m$ is a Weiming number if $f(t)<f(m)$ for every positive
integer $t<m$. The problem, proposed by zxt, asks to prove that there are infinitely many
composite Weiming numbers.

*References:*
- [mathoverflow/509684](https://mathoverflow.net/questions/509684).
- Asked by [*Lasting Howling*](https://mathoverflow.net/users/151440/lasting-howling).
- [OEIS A020475](https://oeis.org/A020475).
-/

@[expose] public section

namespace Mathoverflow509684

/-- The number of integers $k$ with $0\le k\le n$ such that $n$ divides $\binom{n}{k}$. -/
def f (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun k => n ∣ n.choose k).card

/-- A positive integer $m$ is a Weiming number if $f(t)<f(m)$ for all positive $t<m$. -/
def IsWeiming (m : ℕ) : Prop :=
  0 < m ∧ ∀ t : ℕ, 0 < t → t < m → f t < f m

/-- There are infinitely many composite Weiming numbers. -/
@[category research open, AMS 11]
theorem mathoverflow_509684 :
    {m : ℕ | Nat.Composite m ∧ IsWeiming m}.Infinite := by
  sorry

end Mathoverflow509684
