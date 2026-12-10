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
# Stephan's conjecture 66: the progression-free sequence starting $1, 2, 3$

*References:*
- [Ste04] [arxiv/math.0409509](https://arxiv.org/abs/math/0409509)
  **Prove or Disprove. 100 Conjectures from the OEIS** by *Ralf Stephan* (2004),
  Section 2.3.2, Conjecture 66.
- [Ste05] [Status list](https://www.ark.in-berlin.de/conj.txt) by *Ralf Stephan*,
  last changed 2005-10-25, where Conjecture 66 is listed without a solution.
-/

@[expose] public section

namespace Arxiv.«math.0409509»

/-- `NoAP s c` holds when there are no `a, b ∈ s` with `a, b, c` a three-term arithmetic
progression, that is with $a + c = 2b$. -/
def NoAP (s : List ℕ) (c : ℕ) : Bool :=
  s.all fun a ↦ s.all fun b ↦ a + c != 2 * b

/-- The least number larger than every element of `s` that forms no three-term arithmetic
progression with two elements of `s`. The search stops at $2m + 1$, where $m$ is the largest
element, since that value always works (see `noAP_nextTerm`). -/
def nextTerm (s : List ℕ) : ℕ :=
  let m := s.foldr max 0
  ((List.range' (m + 1) (m + 1)).find? (NoAP s)).getD (2 * m + 1)

/-- The first `n + 3` terms of the greedy sequence with start values $1, 2, 3$. -/
def terms : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | n + 1 => let s := terms n; s ++ [nextTerm s]

/-- The term with index `k` (starting from `0`) of the sequence $A_3(1, 2, 3, \cdot)$ of [Ste04].
So `a k` is $A_3(1, 2, 3, k + 1)$ in the $1$-based notation of [Ste04]. -/
def a (k : ℕ) : ℕ := (terms k).getD k 0

/--
Let $A_3(1, 2, 3, n)$ be the sequence with start values $1, 2, 3$ in which each further term is
the smallest number larger than the previous term that builds no three-term arithmetic
progression with earlier terms. Then for $n \ge 1$,
$$A_3(1, 2, 3, n + 2) = 1 + 2^{\lfloor \lg n \rfloor} + \sum_{k=1}^{n} \frac{3^{v_2(k)} + 1}{2}.$$

[Ste04] prints $v_2(n)$ in the summand. We use $v_2(k)$, as in Conjecture 60 of [Ste04]: with
$v_2(n)$ the formula already fails at $n = 2$.
-/
@[category research open, AMS 5 11]
theorem conjecture66 (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = 1 + 2 ^ Nat.log 2 n + ∑ k ∈ Finset.Icc 1 n, (3 ^ padicValNat 2 k + 1) / 2 := by
  sorry

/-- The list `terms n` has `n + 3` elements. -/
@[category API, AMS 5 11]
theorem length_terms (n : ℕ) : (terms n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

/-- The new term forms no three-term arithmetic progression with earlier terms. -/
@[category API, AMS 5 11]
theorem noAP_nextTerm (s : List ℕ) : NoAP s (nextTerm s) = true := by
  have hm : ∀ y ∈ s, y ≤ s.foldr max 0 := fun y hy ↦ by
    simpa using (List.le_max_of_le hy le_rfl : y ≤ s.foldr max ⊥)
  simp only [nextTerm]
  cases h : (List.range' (s.foldr max 0 + 1) (s.foldr max 0 + 1)).find? (NoAP s) with
  | some x => exact List.find?_some h
  | none =>
    simp only [Option.getD_none, NoAP, List.all_eq_true, bne_iff_ne, ne_eq]
    intro x _ y hy
    have := hm y hy
    omega

/-- The first terms are $1, 2, 3, 6, 7, 14, 15, 17, 18, 36$. -/
@[category test, AMS 5 11]
theorem a_initial :
    [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9] = [1, 2, 3, 6, 7, 14, 15, 17, 18, 36] := by
  decide

/-- The formula of `conjecture66` holds for $n = 1$. -/
@[category test, AMS 5 11]
theorem conjecture66_one :
    a 2 = 1 + 2 ^ Nat.log 2 1 + ∑ k ∈ Finset.Icc 1 1, (3 ^ padicValNat 2 k + 1) / 2 := by
  rw [show a 2 = 3 by decide]
  simp

/-- The formula of `conjecture66` holds for $n = 4$, where $v_2(k)$ takes the values $0, 1, 0, 2$
and $A_3(1, 2, 3, 6) = 14$. -/
@[category test, AMS 5 11]
theorem conjecture66_four :
    a 5 = 1 + 2 ^ Nat.log 2 4 + ∑ k ∈ Finset.Icc 1 4, (3 ^ padicValNat 2 k + 1) / 2 := by
  have h3 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have h4 : padicValNat 2 4 = 2 := by
    simpa using padicValNat.prime_pow (p := 2) 2
  have hlog : Nat.log 2 4 = 2 := by
    simpa using Nat.log_pow (b := 2) (by norm_num) 2
  rw [show a 5 = 14 by decide, hlog, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
  simp [h3, h4]

end Arxiv.«math.0409509»
