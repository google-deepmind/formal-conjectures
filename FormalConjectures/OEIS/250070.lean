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
# Smallest number whose symmetric representation of $\sigma$ has a part of width $n$

$a(n)$ is the smallest $k$ such that the symmetric representation of $\sigma(k)$ (SRS) has a part
of width $n$, i.e. the least $k$ with A250068$(k) = n$.

We use the following descriptions from the related entries.
* $r(n) = \lfloor (\sqrt{8n+1} - 1)/2 \rfloor$ is A3056$(n)$, the number of legs on each side of
  the Dyck path of $n$.
* A237048$(n, j)$, $1 \le j \le r(n)$, is $1$ if $j$ is odd and $j \mid n$, or $j$ is even and
  $j \mid n - j/2$, and $0$ otherwise.
* The width of SRS$(n)$ along its $k$-th leg is A249223$(n, k) =
  \sum_{j=1}^{k} (-1)^{j+1}$ A237048$(n, j)$. Along all $2r(n) - 1$ legs from one end of SRS$(n)$
  to the other the widths are symmetric: position $i$ has width A249223$(n, \min(i, 2r(n) - i))$.
* A250068$(n)$ is the largest such width.

*References:*
- [A250070](https://oeis.org/A250070)
- [A250068](https://oeis.org/A250068), [A249223](https://oeis.org/A249223),
  [A237048](https://oeis.org/A237048), [A237593](https://oeis.org/A237593)
-/

@[expose] public section

namespace OeisA250070

/-- A3056: $\lfloor (\sqrt{8n+1} - 1)/2 \rfloor$, the length of row $n$ of A237048. -/
def rowLen (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- A237048$(n, j)$: for odd $j$, $1$ if $j \mid n$; for even $j$, $1$ if $j \mid n - j/2$;
otherwise $0$. -/
def t (n j : ℕ) : ℤ :=
  if j % 2 = 1 then (if (j : ℤ) ∣ (n : ℤ) then 1 else 0)
  else (if (j : ℤ) ∣ (n : ℤ) - ((j / 2 : ℕ) : ℤ) then 1 else 0)

/-- A249223$(n, k)$: the width of the symmetric representation of $\sigma(n)$ along its $k$-th
leg. -/
def width (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 k, (-1) ^ (j + 1) * t n j

/-- The width at position $i$, $1 \le i \le 2r(n) - 1$, of the full symmetric width pattern of the
symmetric representation of $\sigma(n)$. -/
def fullWidth (n i : ℕ) : ℤ := width n (min i (2 * rowLen n - i))

/-- The maximum width of the symmetric representation of $\sigma(n)$ is $m$, i.e.
A250068$(n) = m$. -/
def HasMaxWidth (n : ℕ) (m : ℤ) : Prop :=
  (∃ k ∈ Finset.Icc 1 (rowLen n), width n k = m) ∧ ∀ k ∈ Finset.Icc 1 (rowLen n), width n k ≤ m

instance (n : ℕ) (m : ℤ) : Decidable (HasMaxWidth n m) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- $k = a(n)$: the least $k \ge 1$ whose symmetric representation of $\sigma$ has maximum width
$n$. -/
def IsTerm (n k : ℕ) : Prop := IsLeast {k : ℕ | 1 ≤ k ∧ HasMaxWidth k n} k

/-- The symmetric representation of $\sigma(k)$ consists of a single part: no width is $0$. -/
def SinglePart (k : ℕ) : Prop := ∀ i ∈ Finset.Icc 1 (2 * rowLen k - 1), fullWidth k i ≠ 0

/-- The full width pattern of the symmetric representation of $\sigma(k)$ is unimodal: it weakly
increases up to some position $m$ and weakly decreases from $m$ on. -/
def Unimodal (k : ℕ) : Prop :=
  ∃ m ∈ Finset.Icc 1 (2 * rowLen k - 1),
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ m → fullWidth k i ≤ fullWidth k j) ∧
    (∀ i j, m ≤ i → i ≤ j → j ≤ 2 * rowLen k - 1 → fullWidth k j ≤ fullWidth k i)

instance (k : ℕ) : Decidable (SinglePart k) :=
  inferInstanceAs (Decidable (∀ i ∈ _, _))

@[category test, AMS 11]
theorem a_1 : IsTerm 1 1 :=
  ⟨⟨le_rfl, by decide +kernel⟩, fun j ⟨hj, _⟩ => hj⟩

@[category test, AMS 11]
theorem a_2 : IsTerm 2 6 := by
  refine ⟨⟨by norm_num, by decide +kernel⟩, fun j ⟨hj1, hj⟩ => ?_⟩
  by_contra! h
  interval_cases j <;> revert hj <;> decide +kernel

@[category test, AMS 11]
theorem a_3 : IsTerm 3 60 := by
  refine ⟨⟨by norm_num, by decide +kernel⟩, fun j ⟨hj1, hj⟩ => ?_⟩
  by_contra! h
  interval_cases j <;> revert hj <;> decide +kernel

/-- $a(3) = 60$ has a single part. -/
@[category test, AMS 11]
theorem singlePart_60 : SinglePart 60 := by decide +kernel

/--
"Conjecture: The symmetric representation of sigma for every term consists of a single part and
it is unimodal only for a(1), a(2), and a(4)." - Hartmut F. W. Hoft, Jun 10 2024
-/
@[category research open, AMS 11]
theorem singlePart_and_unimodal_iff :
    ∀ n k : ℕ, 1 ≤ n → IsTerm n k → SinglePart k ∧ (Unimodal k ↔ n = 1 ∨ n = 2 ∨ n = 4) := by
  sorry

end OeisA250070
