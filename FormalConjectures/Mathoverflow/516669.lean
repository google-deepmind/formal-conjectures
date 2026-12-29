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
# MathOverflow 516669

Let $S$ be an $n$-element set. A family $F$ of functions $S \to S$ can *erase* $S$ if some
finite composition of its members (repetitions allowed) is a constant function.
$F$ is *erasure minimal* if it can erase $S$, but deleting any one member makes it impossible.
Let $a(n)$ be the largest size of an erasure minimal family on an $n$-element set.

Question: For $n \ge 3$, does $a(n) = n$?

*References:*
- [mathoverflow/516669](https://mathoverflow.net/questions/516669)
-/

@[expose] public section

namespace Mathoverflow516669

/--
A family $F$ of functions `Fin n → Fin n` can erase `Fin n` if some non-empty composition of
functions in $F$ is a constant function.
-/
def Erases {n : ℕ} (F : Finset (Fin n → Fin n)) : Prop :=
  ∃ l : List (Fin n → Fin n), l ≠ [] ∧ (∀ f ∈ l, f ∈ F) ∧ ∃ c, ∀ x, l.foldl (fun g f => g ∘ f) id x = c

/--
A family $F$ is erasure minimal if $F$ erases `Fin n`, but deleting any element from $F$
results in a family that cannot erase `Fin n`.
-/
def ErasureMinimal {n : ℕ} (F : Finset (Fin n → Fin n)) : Prop :=
  Erases F ∧ ∀ f ∈ F, ¬ Erases (F.erase f)

/--
For $n \ge 3$, the largest size of an erasure minimal family of functions on an $n$-element set is $n$.
-/
@[category research open, question, AMS 5]
theorem mathoverflow_516669 :
    ∀ n : ℕ, 3 ≤ n → IsGreatest {k | ∃ F : Finset (Fin n → Fin n), ErasureMinimal F ∧ F.card = k} n := by
  sorry

end Mathoverflow516669
