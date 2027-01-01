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
# MathOverflow 521056: cycle lengths of a digit-reversal map

*References:*
- [MathOverflow 521056](https://mathoverflow.net/questions/521056)
  **Cycles of the digit-reversal map $f(a) = \lfloor a/2 \rfloor + \lfloor rev(a)/2 \rfloor$:
  Is the set of impossible cycle lengths finite?**

For $a \ge 0$, let $R(a)$ be the integer obtained by reversing the decimal digits of $a$
(leading zeros are discarded). Define $f(a) = \lfloor a/2 \rfloor + \lfloor R(a)/2 \rfloor$.
A $k$-cycle is a tuple of $k$ distinct non-negative integers cycled by $f$. A search over
trajectories starting at $a \le 5 \cdot 10^6$ found only the cycle lengths $1, 8, 17, 36$.
The question asks whether the set of positive integers $k$ such that $f$ has no cycle of
length $k$ is finite or infinite.
-/

@[expose] public section

namespace Mathoverflow521056

/-- The integer $R(a)$ obtained by reversing the decimal digits of $a$. -/
def digitReverse (a : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 a).reverse

/-- The map $f(a) = \lfloor a/2 \rfloor + \lfloor R(a)/2 \rfloor$. -/
def f (a : ℕ) : ℕ :=
  a / 2 + digitReverse a / 2

/-- The positive integers $k$ such that $f$ has no point of minimal period $k$, i.e. $f$ has no
cycle of length $k$. -/
def impossibleCycleLengths : Set ℕ :=
  {k | 1 ≤ k ∧ ∀ a : ℕ, Function.minimalPeriod f a ≠ k}

/-- $R(6946) = 6496$. -/
@[category test, AMS 11 37]
theorem digitReverse_6946 : digitReverse 6946 = 6496 := by
  decide +kernel

/-- The even decimal palindrome $22$ is a fixed point of $f$. -/
@[category test, AMS 11 37]
theorem f_22 : f 22 = 22 := by
  decide +kernel

/-- The orbit of $38$ is $38 \to 60 \to 33 \to 32 \to 27 \to 49 \to 71 \to 43 \to 38$. -/
@[category test, AMS 11 37]
theorem orbit_38 : (List.range 8).map (f^[·] 38) = [38, 60, 33, 32, 27, 49, 71, 43] := by
  decide +kernel

/-- $38$ lies on a cycle of length $8$. -/
@[category test, AMS 11 37]
theorem minimalPeriod_38 : Function.minimalPeriod f 38 = 8 := by
  have h8 : f^[8] 38 = 38 := by decide +kernel
  have hper : Function.IsPeriodicPt f 8 38 := h8
  have hpos : 0 < Function.minimalPeriod f 38 := hper.minimalPeriod_pos (by norm_num)
  have hdvd : Function.minimalPeriod f 38 ∣ 8 := hper.minimalPeriod_dvd
  have hne : ∀ m ∈ Finset.Ico 1 8, f^[m] 38 ≠ 38 := by decide +kernel
  have hle : Function.minimalPeriod f 38 ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
  have hlt := lt_or_eq_of_le hle
  rcases hlt with hlt | heq
  · exact absurd (Function.iterate_minimalPeriod (f := f) (x := 38))
      (hne _ (Finset.mem_Ico.mpr ⟨hpos, hlt⟩))
  · exact heq

/--
Is the set of positive integers $k$ for which $f$ has no cycle of length $k$ finite?
-/
@[category research open, question, AMS 11 37]
theorem mathoverflow_521056 : impossibleCycleLengths.Finite := by
  sorry

end Mathoverflow521056
