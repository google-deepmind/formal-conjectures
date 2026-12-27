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
# Mathoverflow 504012: Universality of diagonal quadratic forms over sparse sets

For positive integers $b\le c\le d$, a set $S\subseteq\mathbb N$ is $(b,c,d)$-universal if every
natural number is $w^2+bx^2+cy^2+dz^2$ with $w,x,y,z\in S$. Zhi-Wei Sun asked whether such a
sparse set exists; this existence question follows from a theorem of Erdős and Nathanson.
He also conjectured exactly which triples make two particular sparse sets universal.

*References:*
- [mathoverflow/504012](https://mathoverflow.net/questions/504012).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A389523](https://oeis.org/A389523).
-/

@[expose] public section

namespace Mathoverflow504012

/-- The form $w^2+bx^2+cy^2+dz^2$ represents every natural number with $w,x,y,z\in S$. -/
def IsUniversal (b c d : ℕ) (S : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
    w ^ 2 + b * x ^ 2 + c * y ^ 2 + d * z ^ 2 = n

/-- The set of $(p-1)/2$ where $p=1$ or $p$ is an odd prime. -/
def S₁ : Set ℕ := {m | m = 0 ∨ (2 * m + 1).Prime}

/-- The set of $m$ such that $2m$ is zero or a practical number. -/
def S₂ : Set ℕ := {m | 2 * m = 0 ∨ (2 * m).IsPractical}

/-- There is a triple of positive integers $b\le c\le d$ and a set $S\subseteq\mathbb N$ of
natural density zero that is $(b,c,d)$-universal.
This follows from [Erdős and Nathanson, *Lagrange's Theorem and Thin Subsequences of Squares*,
Theorem 1](https://www.renyi.hu/~p_erdos/1981-08.pdf#page=5), by taking the square roots of their
thin set of squares together with $0$, and setting $b=c=d=1$. -/
@[category research solved, AMS 11]
theorem mathoverflow_504012.variants.existence :
    ∃ b c d : ℕ, 1 ≤ b ∧ b ≤ c ∧ c ≤ d ∧
      ∃ S : Set ℕ, S.HasDensity 0 ∧ IsUniversal b c d S := by
  sorry

/-- The triples conjectured to make $S_1$ universal. -/
def triples₁ : List (ℕ × ℕ × ℕ) :=
  [(1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 7), (1, 2, 12), (1, 3, 5),
   (1, 3, 6), (2, 2, 3), (2, 2, 5), (2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 3, 7),
   (2, 3, 9), (2, 3, 10), (2, 4, 4), (2, 4, 5), (2, 4, 9), (2, 4, 10), (2, 4, 11),
   (2, 4, 12), (2, 5, 7), (2, 5, 8), (2, 5, 9)]

/-- The triples conjectured to make $S_2$ universal. -/
def triples₂ : List (ℕ × ℕ × ℕ) :=
  [(1, 2, 2), (1, 2, 3), (1, 2, 5), (1, 2, 6), (1, 2, 7), (1, 2, 8), (1, 2, 10),
   (1, 2, 11), (1, 2, 14), (2, 2, 3), (2, 2, 5), (2, 2, 7), (2, 3, 3), (2, 3, 5),
   (2, 3, 6), (2, 3, 7), (2, 3, 10), (2, 4, 5), (2, 5, 6), (2, 5, 8)]

/-- Conjecture (i): for positive integers $b\le c\le d$, $S_1$ is $(b,c,d)$-universal if and
only if $(b,c,d)$ is one of the $25$ listed triples. -/
@[category research open, AMS 11]
theorem mathoverflow_504012.variants.primes :
    ∀ b c d : ℕ, 1 ≤ b → b ≤ c → c ≤ d →
      (IsUniversal b c d S₁ ↔ (b, c, d) ∈ triples₁) := by
  sorry

/-- Conjecture (ii): for positive integers $b\le c\le d$, $S_2$ is $(b,c,d)$-universal if and
only if $(b,c,d)$ is one of the $20$ listed triples. -/
@[category research open, AMS 11]
theorem mathoverflow_504012.variants.practical :
    ∀ b c d : ℕ, 1 ≤ b → b ≤ c → c ≤ d →
      (IsUniversal b c d S₂ ↔ (b, c, d) ∈ triples₂) := by
  sorry

end Mathoverflow504012
