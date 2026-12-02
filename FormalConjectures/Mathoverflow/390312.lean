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
# Mathoverflow 390312

For a commutative integral domain $R$ and $a, b \in R$, a *division chain* starting from $(a, b)$
is a sequence $r_{-1} = a$, $r_0 = b$, and $r_k = r_{k-1} s_k + r_{k-2}$ ($k \ge 1$) with quotients
$s_k \in R$; it terminates at length $m$ if $r_m = 0$ and $r_i \neq 0$ for $0 \le i < m$. For each
integer $n > 5$, does there exist an integral domain $R$ in which every comaximal pair $(a, b)$
($a R + b R = R$) admits a terminating division chain of length at most $n$, while some comaximal
pair admits no terminating division chain of smaller length?

The answer is yes unconditionally for every integer $n \ge 1$ (and in particular every $n > 5$),
uniformly in every universe `Type u`, including strict exact length-$n$ termination whenever
$b \neq 0$; for $n \ge 3$ one constructs a countable characteristic-zero $\mathbb{Q}$-algebra
integral domain with unit group $\mathbb{Q}^\times$ via iterated directed colimits of universal
chain extensions over $\mathbb{Q}[X]$.

*Reference:* [mathoverflow/390312](https://mathoverflow.net/questions/390312) asked by
[*Pace Nielsen*](https://mathoverflow.net/users/12166/pace-nielsen)
-/

@[expose] public section

namespace Mathoverflow390312

universe u

/-- Division-chain remainders: `rem a b s k` represents $r_{k-1}$ with quotients `s`. -/
def rem {R : Type u} [CommRing R] (a b : R) (s : ℕ → R) : ℕ → R
  | 0 => a
  | 1 => b
  | (k + 2) => rem a b s (k + 1) * s (k + 2) + rem a b s k

/-- Existence of a division chain for `(a, b)` reaching $r_m = 0$. -/
def TermBy {R : Type u} [CommRing R] (a b : R) (m : ℕ) : Prop :=
  ∃ s : ℕ → R, rem a b s (m + 1) = 0

set_option linter.style.formal_proof_palomar false in
/--
For every integer `n > 5`, there exists a commutative integral domain `R : Type u` in which every
comaximal pair admits a terminating division chain of length at most `n`, while some comaximal pair
admits no terminating division chain of strictly smaller length.
-/
@[category research solved, question, AMS 13 19 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-390312/blob/ffceeccd5c354850d7a4e57768630d81597c4a45/Mathoverflow390312.lean#L3140"]
theorem mathoverflow_390312 :
    ∀ n : ℕ, 5 < n →
      ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R),
        (∀ a b : R, IsCoprime a b → ∃ m ≤ n, TermBy a b m) ∧
        (∃ a b : R, IsCoprime a b ∧ ∀ m < n, ¬ TermBy a b m) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Strengthened form of [mathoverflow/390312](https://mathoverflow.net/questions/390312) for all
`n ≥ 1`, simultaneously achieving at-most-`n` termination and strict exact length-`n` termination
($r_n = 0$ and $r_i \neq 0$ for all $0 \le i < n$) for every comaximal pair `(a, b)` with `b ≠ 0`.
-/
@[category research solved, AMS 13 19 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-390312/blob/ffceeccd5c354850d7a4e57768630d81597c4a45/Mathoverflow390312.lean#L3158"]
theorem mathoverflow_390312.variants.all_pos :
    ∀ n : ℕ, 1 ≤ n →
      ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R),
        (∀ a b : R, IsCoprime a b → ∃ m ≤ n, TermBy a b m) ∧
        (∀ a b : R, IsCoprime a b → b ≠ 0 →
          ∃ s : ℕ → R, rem a b s (n + 1) = 0 ∧ ∀ i < n, rem a b s (i + 1) ≠ 0) ∧
        (∃ a b : R, IsCoprime a b ∧ ∀ m < n, ¬ TermBy a b m) := by
  sorry

end Mathoverflow390312
