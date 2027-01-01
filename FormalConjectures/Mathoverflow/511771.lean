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
# Mathoverflow 511771

Let $c : \mathbb{N} \to \{0, 1\}$ be the Champernowne sequence, obtained by concatenating the
binary expansions of $0, 1, 2, 3, \dots$ If $p : \mathbb{N} \to \mathbb{N}$ is a strictly
increasing polynomial (with values in $\mathbb{N}$), is the subsequence $c \circ p$ disjunctive,
that is, does every finite binary word occur in it?

*References:*
- [mathoverflow/511771](https://mathoverflow.net/questions/511771)
-/

@[expose] public section

namespace Mathoverflow511771

/-- The binary digits of $n$, most significant digit first. By convention $0$ is written as
$[0]$. -/
def binaryDigits (n : ℕ) : List (Fin 2) :=
  if n = 0 then [0] else (Nat.digits 2 n).reverse.map (Fin.ofNat 2)

/-- The concatenation of the binary expansions of $0, 1, \dots, n$. -/
def champernownePrefix : ℕ → List (Fin 2)
  | 0 => binaryDigits 0
  | n + 1 => champernownePrefix n ++ binaryDigits (n + 1)

/-- The Champernowne sequence in base two: the $i$-th term is the $i$-th digit of the
concatenation of the binary expansions of $0, 1, 2, \dots$ -/
def champernowne (i : ℕ) : Fin 2 :=
  (champernownePrefix i).getD i 0

/-- A sequence $s$ is disjunctive if every finite word occurs as a block of consecutive terms. -/
def Disjunctive {α : Type*} (s : ℕ → α) : Prop :=
  ∀ w : List α, ∃ i : ℕ, ∀ (j : ℕ) (hj : j < w.length), s (i + j) = w[j]

/-- For every strictly increasing polynomial $p$, the subsequence
$c \circ p$ of the binary Champernowne sequence is disjunctive. -/
@[category research open, question, AMS 11 68]
theorem mathoverflow_511771 :
    ∀ (P : Polynomial ℚ) (p : ℕ → ℕ), (∀ n : ℕ, P.eval (n : ℚ) = (p n : ℚ)) →
      StrictMono p → Disjunctive (champernowne ∘ p) := by
  sorry

/-- The sequence begins $0, 1, 1, 0, 1, 1, 1, 0, 0, \dots$ -/
@[category test, AMS 11]
theorem champernowne_start : (List.range 9).map champernowne = [0, 1, 1, 0, 1, 1, 1, 0, 0] := by
  decide

end Mathoverflow511771
