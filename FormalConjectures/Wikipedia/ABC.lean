/-
Copyright 2025 The Formal Conjectures Authors.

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
# *abc* conjecture

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Abc_conjecture)

*Claimed proof:*
- [OAI26] OpenAI, *The abc conjecture*, OpenAI Math Release preprint (December 2026, not yet
  refereed), [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf).
  Its [Lean development](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean)
  states and proves `abc`, `abc.variants.lt_constant_mul` and `abc.variants.quality` with the
  statements given here.
-/

@[expose] public section

namespace ABC

/--
The radical of `n` denoted is the product of the distinct prime factors of `n`.
-/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

@[category test, AMS 11]
theorem radical_16 : radical 16 = 2 := by
  have : Nat.primeFactors 16 = {2} := by
    rw [show 16 = 2 ^ 4 by decide, Nat.primeFactors_pow]
    · norm_num
    · decide
  norm_num [radical, this]

@[category test, AMS 11]
theorem radical_17 : radical 17 = 17 := by
  rw [radical, Nat.Prime.primeFactors (by norm_num), Finset.prod_singleton, id]

@[category test, AMS 11]
theorem radical_12 : radical 12 = 6 := by
  rw [radical, show 12 = 2^2 * 3 by rfl, Nat.primeFactors_mul (by norm_num)
    (by norm_num), Nat.primeFactors_pow _ (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  rfl

/--
Quality `q(a, b, c)` of the triple `(a, b, c)` is defined as `q(a,b,c) = log (c) / log (rad(abc))`.
-/
noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log

/--
For every positive real number `ε`, there exist only finitely many triples `(a, b, c)` of coprime positive integers, with `a + b = c`, such that `c > rad(abc)^(1+ε)`

OpenAI has announced a proof [OAI26] (preprint, not yet refereed).
-/
@[category research open, AMS 11]
theorem abc (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite := by
  sorry

/--
For every positive real number ε, there exists a constant `K_ε` such that for all triples (a, b, c) of coprime positive integers, with a + b = c we have `c < K_ε rad(abc)^(1+ε)`.

OpenAI has announced a proof [OAI26] (preprint, not yet refereed).
-/
@[category research open, AMS 11]
theorem abc.variants.lt_constant_mul (ε : ℝ) (hε : 0 < ε) : ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε) := by
  sorry

/--
For every positive real number ε, there exist only finitely many triples `(a, b, c)` of coprime positive integers with `a + b = c` such that `q(a, b, c) > 1 + ε`.

OpenAI has announced a proof [OAI26] (preprint, not yet refereed).
-/
@[category research open, AMS 11]
theorem abc.variants.quality (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite := by
  sorry

/--
The $abc$ conjecture implies Fermat's Last Theorem for all sufficiently large exponents. After
dividing out $\gcd(x, y)$, applying $abc$ with $\varepsilon = 1$ to $x^n + y^n = z^n$ gives
$z^n < K \operatorname{rad}(x^n y^n z^n)^2 \le K (xyz)^2 < K z^6$, which fails once $n$ is large.

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Abc_conjecture#Consequences)
-/
@[category textbook, AMS 11, formal_proof using lean4 at
  "https://github.com/AlejandroUN/abc-implies-flt/blob/f44ac6a82e0e7890be9c87cf5179e8be85c1ddbd/AbcImpliesFlt.lean"]
theorem fermatLastTheoremFor_eventually_of_abc (habc : type_of% abc) :
    ∀ᶠ n in Filter.atTop, FermatLastTheoremFor n := by
  sorry

end ABC
