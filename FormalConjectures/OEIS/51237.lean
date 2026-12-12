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
# Lexicographically earliest prime pyramid

Row $n$ of a prime pyramid is an arrangement of $1, \dots, n$ that begins with $1$, ends with $n$,
and in which the sum of any two adjacent entries is prime. A51237 lists, for each $n$, the
lexicographically earliest such row.

A55265 is the sequence with $b(1) = 1$ in which $b(n)$ is the smallest positive integer not
already in the sequence such that $b(n) + b(n-1)$ is prime.

*References:*
- [A51237](https://oeis.org/A051237)
- [A55265](https://oeis.org/A055265)
- R. K. Guy, *Unsolved Problems in Number Theory*, Section C1.
-/

@[expose] public section

namespace OeisA51237

/-- $l$ is a row of size $n$ of a prime pyramid: a permutation of $1, \dots, n$ that starts with
$1$, ends with $n$, and whose adjacent entries have prime sums. -/
def IsPyramidRow (n : ℕ) (l : List ℕ) : Prop :=
  l.Perm ((List.range n).map (· + 1)) ∧ l.head? = some 1 ∧ l.getLast? = some n ∧
    List.IsChain (fun a b => (a + b).Prime) l

/-- $l$ is the lexicographically earliest prime pyramid row of size $n$, i.e. row $n$ of
A51237. -/
def IsEarliestRow (n : ℕ) (l : List ℕ) : Prop :=
  IsPyramidRow n l ∧ ∀ m : List ℕ, IsPyramidRow n m → l ≤ m

/-- The first $n + 1$ terms of A55265, most recent first. If no admissible next term existed,
`sInf ∅ = 0` would be used, but one always exists by Dirichlet's theorem. -/
noncomputable def bList : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => sInf {m : ℕ | 0 < m ∧ m ∉ bList n ∧ ((bList n).headD 0 + m).Prime} :: bList n

/-- A55265 (offset $1$): $b(1) = 1$, and each later term is the smallest unused positive integer
whose sum with the previous term is prime. -/
noncomputable def b (n : ℕ) : ℕ := (bList (n - 1)).headD 0

@[category test, AMS 5]
theorem isPyramidRow_five : IsPyramidRow 5 [1, 4, 3, 2, 5] := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton]
  norm_num

@[category test, AMS 5]
theorem not_isPyramidRow_five : ¬ IsPyramidRow 5 [1, 2, 3, 4, 5] := by
  rintro ⟨-, -, -, h⟩
  simp only [List.isChain_cons_cons] at h
  norm_num at h

@[category test, AMS 11]
theorem b_1 : b 1 = 1 := rfl

@[category test, AMS 11]
theorem b_2 : b 2 = 2 := by
  have h : sInf {m : ℕ | 0 < m ∧ ¬m = 1 ∧ (1 + m).Prime} = 2 := by
    refine le_antisymm (Nat.sInf_le ⟨by norm_num, by simp, by norm_num⟩) ?_
    refine le_csInf ⟨2, by norm_num, by simp, by norm_num⟩ fun m ⟨hm, hm1, _⟩ => ?_
    omega
  simp [b, bList, h]

/--
"It appears that the limit of the rows of the lexicographically earliest prime pyramid is
A055265 (see comment in that sequence)."

The limit is taken entrywise: for every position $k \ge 1$, the $k$-th entry of the earliest row
of size $n$ equals $b(k)$ for all sufficiently large $n$. This includes the claim that an earliest
row exists for all large $n$.
-/
@[category research open, AMS 5 11]
theorem rows_tendsto_b : ∀ k : ℕ, 1 ≤ k → ∀ᶠ n : ℕ in Filter.atTop,
    ∃ l : List ℕ, IsEarliestRow n l ∧ l[k - 1]? = some (b k) := by
  sorry

end OeisA51237
