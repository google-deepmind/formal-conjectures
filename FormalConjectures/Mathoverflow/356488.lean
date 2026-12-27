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
# Mathoverflow 356488: Positivity and unboundedness of a signed remainder sum

Let
$$r(b) = \sum_{k=1}^{\lfloor (b-1)/2 \rfloor} (b \bmod k)$$
and
$$z(m) = \sum_{n=1}^{m} (-1)^{r(n)},$$
where $(-1)^0 = 1$. The function $z$ appears to grow without bound, very slowly, and no value
$z(m) \leq 0$ has been observed. The question asks whether $z$ is unbounded, and whether
$z(m) > 0$ for every $m \geq 1$.

*References:*
- [mathoverflow/356488](https://mathoverflow.net/questions/356488)
-/

@[expose] public section

namespace Mathoverflow356488

/-- $r(b) = \sum_{k=1}^{\lfloor (b-1)/2 \rfloor} (b \bmod k)$. -/
def r (b : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 ((b - 1) / 2), b % k

/-- $z(m) = \sum_{n=1}^{m} (-1)^{r(n)}$. -/
def z (m : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 m, (-1 : ℤ) ^ r n

/-- Is $z$ unbounded? -/
@[category research open, question, AMS 11]
theorem mathoverflow_356488 : ¬ Bornology.IsBounded (Set.range z) := by
  sorry

/-- Is $z(m) > 0$ for every $m \in \mathbb{N}$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_356488.variants.positive : ∀ m : ℕ, 1 ≤ m → 0 < z m := by
  sorry

end Mathoverflow356488
