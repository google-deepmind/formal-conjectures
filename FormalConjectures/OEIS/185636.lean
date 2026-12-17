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
# Number of $0 \le k < n$ such that $n + k$ and $n + k^2$ are both prime

The sequence $a(n)$ (for $n \ge 1$) counts the number of integers $k$ with $0 \le k < n$ such that
$n + k$ and $n + k^2$ are both prime:
$$a(n) = |\{0 \le k < n : n + k \text{ and } n + k^2 \text{ are both prime}\}|.$$

*References:*
- [A185636](https://oeis.org/A185636)
- Z.-W. Sun, "Conjectures on representations involving primes", in: M. Nathanson (ed.),
  Combinatorial and Additive Number Theory II: CANT, Springer Proc. in Math. & Stat.,
  Vol. 220, Springer, New York, 2017, pp. 279-310,
  [arXiv:1211.1588](https://arxiv.org/abs/1211.1588).
- Z.-W. Sun, "Problems on combinatorial properties of primes",
  [arXiv:1402.6641](https://arxiv.org/abs/1402.6641).
-/

@[expose] public section

namespace OeisA185636

/-- Number of integers $0 \le k < n$ such that $n + k$ and $n + k^2$ are both prime. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun k => (n + k).Prime ∧ (n + k ^ 2).Prime).card

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by decide

@[category test, AMS 11]
theorem a_7 : a 7 = 3 := by decide

@[category test, AMS 11]
theorem a_14 : a 14 = 1 := by decide

/-- Equivalence between the strict-bound conjecture ($a(n) > 0$ for all $n > 1$) and the
inclusive-bound formulation (for each $n = 1, 2, 3, \ldots$ there is an integer $k$ among
$0, \ldots, n$ such that $n + k$ and $n + k^2$ are both prime). At $n = 1$, $k = 1$ witnesses
$1 + 1 = 2$ and $1 + 1^2 = 2$; for $n > 1$, $n + n = 2n$ is composite so any witness $k \le n$
satisfies $k < n$. -/
@[category API, AMS 11]
theorem forall_gt_one_pos_iff :
    (∀ n : ℕ, 1 < n → 0 < a n) ↔
      ∀ n : ℕ, 0 < n → ∃ k ≤ n, (n + k).Prime ∧ (n + k ^ 2).Prime := by
  constructor
  · intro h n hn
    by_cases hn1 : n = 1
    · subst n
      exact ⟨1, le_rfl, by decide, by decide⟩
    · have hk := h n (by omega)
      rw [a, Finset.card_pos] at hk
      obtain ⟨k, hk⟩ := hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨k, hk.1.le, hk.2.1, hk.2.2⟩
  · intro h n hn
    obtain ⟨k, hk, hp, hq⟩ := h n (by omega)
    have hkne : k ≠ n := by
      intro heq
      subst k
      have hdvd : 2 ∣ n + n := ⟨n, by omega⟩
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h2 | h2 <;> omega
    rw [a, Finset.card_pos]
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_ne hk hkne), hp, hq⟩⟩

/--
Conjecture: $a(n) > 0$ for all $n > 1$.

Equivalently (by `forall_gt_one_pos_iff`), for each $n = 1, 2, 3, \ldots$ there is an integer $k$
among $0, \ldots, n$ such that $n + k$ and $n + k^2$ are both prime (Zhi-Wei Sun's 2017
USD 100 prize formulation).
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 1 < n) : 0 < a n := by
  sorry

end OeisA185636
