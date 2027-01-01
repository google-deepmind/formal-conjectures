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
# Are $0$-additive sequences always regular?

*References:*
- [mathoverflow/470827](https://mathoverflow.net/questions/470827)
  asked by user [*Sayan Dutta*](https://mathoverflow.net/users/311366/sayan-dutta)
- S. R. Finch, *Are 0-additive sequences always regular?*, Amer. Math. Monthly **99** (1992),
  671–673, [doi:10.1080/00029890.1992.11995911](https://doi.org/10.1080/00029890.1992.11995911)
- R. Queneau, *Sur les suites s-additives*, J. Combin. Theory Ser. A **12** (1972), 31–71,
  [doi:10.1016/0097-3165(72)90083-0](https://doi.org/10.1016/0097-3165(72)90083-0)

A strictly increasing sequence of positive integers is $0$-additive with base $\{a, b\}$
($0 < a < b$) when $a_1 = a$, $a_2 = b$, and for $n > 2$, $a_n$ is the least integer exceeding
$a_{n-1}$ that is not of the form $a_i + a_j$ with $1 \le i < j < n$. It is regular when its
successive differences are eventually periodic. Queneau computed the periods for the bases
$\{1, k\}$ and $\{2, k\}$.

In Lean the sequence is indexed from $0$.
-/

@[expose] public section

namespace Mathoverflow470827

/-- `u` is the $0$-additive sequence with base $\{a, b\}$ (indexed from $0$). -/
def IsZeroAdditive (a b : ℕ) (u : ℕ → ℕ) : Prop :=
  u 0 = a ∧ u 1 = b ∧ ∀ n, 2 ≤ n →
    u n = sInf {m : ℕ | u (n - 1) < m ∧ ¬ ∃ i j : ℕ, i < j ∧ j < n ∧ u i + u j = m}

/-- The successive differences of `u` are eventually periodic. -/
def IsRegular (u : ℕ → ℕ) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → u (n + p + 1) - u (n + p) = u (n + 1) - u n

/-- An arithmetic progression is regular. -/
@[category test, AMS 11]
theorem isRegular_arith (c d : ℕ) : IsRegular (fun n => c + d * n) :=
  ⟨0, 1, Nat.one_pos, fun n _ => by simp only [mul_add, mul_one]; omega⟩

/--
Finch's conjecture: every $0$-additive sequence (with a two-element base $\{a, b\}$,
$0 < a < b$) is regular.
-/
@[category research open, AMS 11]
theorem zeroAdditive_isRegular :
    ∀ a b : ℕ, 0 < a → a < b → ∀ u : ℕ → ℕ, IsZeroAdditive a b u → IsRegular u := by
  sorry

end Mathoverflow470827
