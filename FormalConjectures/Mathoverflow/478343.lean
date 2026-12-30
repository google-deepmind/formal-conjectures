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
# Mathoverflow 478343

For $a > 0$, let a subset $I \subseteq \{1, \dots, n\}$ be $b$-good if $|I| \geq b n$ and the gap
between consecutive elements is at most $1/b$. The question asks if for any $a > 0$, there exists
a $b = b(a) > 0$ such that every $A \subseteq \{1, \dots, n\}$ with $|A| \geq an$ contains a
$b$-good subset $I \subseteq A$.

*References:*
- [mathoverflow/478343](https://mathoverflow.net/questions/478343), asked by user
  [*JustSomeGuy*](https://mathoverflow.net/users/70853/justsomeguy).
-/

@[expose] public section

namespace Mathoverflow478343

open Finset Real

/--
A subset $I \subseteq \{1, \dots, n\}$ is $b$-good if it has density at least $b$ and the
gap between consecutive elements is at most $1/b$.
-/
def IsBGood (n : ℕ) (b : ℝ) (I : Finset ℕ) : Prop :=
  (b * n ≤ I.card) ∧
  (∀ x y : ℕ, x ∈ I → y ∈ I → x < y → (∀ z ∈ I, ¬(x < z ∧ z < y)) →
    (y - x : ℝ) ≤ 1 / b)

/--
Conjecture: For every $a > 0$, there exists $b > 0$ such that every subset
$A \subseteq \{1, \dots, n\}$
with $|A| \geq an$ contains a $b$-good subset $I \subseteq A$.
-/
@[category research open, question, AMS 5]
theorem mathoverflow_478343 :
    ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 1 ≤ n → ∀ A : Finset ℕ,
      A ⊆ Icc 1 n → (a * n ≤ A.card) → ∃ I : Finset ℕ, I ⊆ A ∧ IsBGood n b I := by
  sorry

end Mathoverflow478343
