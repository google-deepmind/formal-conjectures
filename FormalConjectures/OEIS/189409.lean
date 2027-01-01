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
# Primorial squared plus one

The sequence $a(n)$ is defined by $a(n) = (p_n\#)^2 + 1$, where $p_n\# = \prod_{k=0}^{n-1} p_k$
is the $n$-th primorial (A002110).

*References:*
- [A189409](https://oeis.org/A189409)
-/

@[expose] public section

namespace OeisA189409

/-- The sequence $a(n) = (p_n\#)^2 + 1$. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Nat.kthPrimorial n) ^ 2 + 1

@[category test, AMS 11]
theorem a_0 : a 0 = 2 := by simp [a]

@[category test, AMS 11]
theorem a_1 : a 1 = 5 := by simp [a]

@[category test, AMS 11]
theorem a_2 : a 2 = 37 := by simp [a]

@[category test, AMS 11]
theorem a_3 : a 3 = 901 := by simp [a]

@[category test, AMS 11]
theorem a_4 : a 4 = 44101 := by simp [a]

@[category API, AMS 11]
private lemma kthPrimorial_nine : Nat.kthPrimorial 9 = 223092870 := by
  have hnth : ∀ p k, p.Prime → Nat.count Nat.Prime p = k → Nat.nth Nat.Prime k = p := by
    intro p k hp hk
    rw [← hk]
    exact Nat.nth_count hp
  have h4 : Nat.nth Nat.Prime 4 = 11 := hnth 11 4 (by decide) (by decide)
  have h5 : Nat.nth Nat.Prime 5 = 13 := hnth 13 5 (by decide) (by decide)
  have h6 : Nat.nth Nat.Prime 6 = 17 := hnth 17 6 (by decide) (by decide)
  have h7 : Nat.nth Nat.Prime 7 = 19 := hnth 19 7 (by decide) (by decide)
  have h8 : Nat.nth Nat.Prime 8 = 23 := hnth 23 8 (by decide) (by decide)
  simp only [Nat.kthPrimorial_succ, h4, h5, h6, h7, h8]
  norm_num

/--
It is unknown whether or not numbers in this sequence are always squarefree.
- _John M. Campbell_, Apr 21 2011

The answer is no: $a(9) = 223092870^2 + 1 = 49770428644836901 = 29^2 \cdot 53 \cdot 1116604864937$.
Indeed $223092870 \equiv 800 \pmod{841}$ and $800^2 + 1 = 640001 = 841 \cdot 761$.
For $n \le 1000$ and primes $q < 2 \cdot 10^7$ this is the only case of $q^2 \mid a(n)$.
This was first shown in the OEIS Open project, see T. Adamczewski, OEIS Open: How many
conjectures can language models turn into theorems?,
[arXiv:2608.11941](https://arxiv.org/abs/2608.11941). A kernel-checked Lean proof of exactly
this statement is at [oeis-a189409](https://github.com/DevSingh05/oeis-a189409).
-/
@[category research solved, question, AMS 11]
theorem conjecture_1 : ¬ ∀ n : ℕ, Squarefree (a n) := by
  intro h
  have h9 : Squarefree (a 9) := h 9
  have hdvd : 29 * 29 ∣ a 9 := by
    refine ⟨59180057841661, ?_⟩
    rw [a, kthPrimorial_nine]
    norm_num
  have hu : IsUnit (29 : ℕ) := h9 29 hdvd
  rw [Nat.isUnit_iff] at hu
  omega

/--
It is unknown whether or not there exist infinitely many primes in this sequence.
- _John M. Campbell_, Apr 21 2011
-/
@[category research open, question, AMS 11]
theorem conjecture_2 : Set.Infinite {n : ℕ | (a n).Prime} := by
  sorry

end OeisA189409
