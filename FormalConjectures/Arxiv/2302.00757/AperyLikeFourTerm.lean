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
# Apéry-like sequences defined by four-term recurrence relations

*Reference:* [arXiv:2302.00757](https://arxiv.org/abs/2302.00757)

**Apéry-like sequences defined by four-term recurrence relations**
by *Shaun Cooper*

The integer-valued sequence `T` with $T(0) = 1$ and
$$(n + 1)^3 T(n + 1) = 2(2n + 1)(5n^2 + 5n + 2) T(n) - 8n(7n^2 + 1) T(n - 1) +
22n(2n - 1)(n - 1) T(n - 2)$$
is conjectured to satisfy the supercongruence $T(pn) \equiv T(n) \pmod{p^2}$ for $p = 2, 59, 5581$
(the modulo $p^2$ clause of Conjecture 11.1). The abstract adds that the supercongruence holds for
no other prime $p < 10^4$.

Cooper also conjectured a Lucas congruence for `T` modulo every prime $p$ (Conjecture 5.1). This
was proved by Beukers, Tsai and Ye in
[Lucas congruences using modular forms](https://arxiv.org/abs/2408.16616) (Theorem 1.2), so it is
not formalized here.
-/

@[expose] public section

namespace Arxiv.«2302.00757»

/-- The sequence `T`, defined over $\mathbb{Q}$ by the four-term recurrence and $T(0) = 1$. The
terms $T(-1)$ and $T(-2)$ have coefficient $0$, so the first two steps are written out. -/
def T : ℕ → ℚ
  | 0 => 1
  | 1 => 2 * (2 * 0 + 1) * (5 * 0 ^ 2 + 5 * 0 + 2) * T 0 / 1 ^ 3
  | 2 => (2 * (2 * 1 + 1) * (5 * 1 ^ 2 + 5 * 1 + 2) * T 1 - 8 * 1 * (7 * 1 ^ 2 + 1) * T 0) / 2 ^ 3
  | n + 3 =>
    (2 * (2 * ((n : ℚ) + 2) + 1) * (5 * ((n : ℚ) + 2) ^ 2 + 5 * ((n : ℚ) + 2) + 2) * T (n + 2)
      - 8 * ((n : ℚ) + 2) * (7 * ((n : ℚ) + 2) ^ 2 + 1) * T (n + 1)
      + 22 * ((n : ℚ) + 2) * (2 * ((n : ℚ) + 2) - 1) * ((n : ℚ) + 2 - 1) * T n) /
      ((n : ℚ) + 3) ^ 3

/-- The supercongruence $T(pn) \equiv T(n) \pmod{p^2}$ for all positive integers $n$, conjectured
for $p = 2, 59, 5581$: the modulo $p^2$ clause of Conjecture 11.1 of Cooper. -/
@[category research open, AMS 11]
theorem T_supercongruence :
    ∃ t : ℕ → ℤ, (∀ n, (t n : ℚ) = T n) ∧
      ∀ p ∈ ({2, 59, 5581} : Set ℕ), ∀ n : ℕ, 0 < n → t (p * n) ≡ t n [ZMOD (p : ℤ) ^ 2] := by
  sorry

end Arxiv.«2302.00757»
