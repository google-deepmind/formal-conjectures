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
# Mathoverflow 392622: Density of fixed linear combinations of powers of two and three

Fix integers $c_1,\ldots,c_m$. Let $Y$ be the set of integers $y$ for which there exist
nonnegative integers $x_1,\ldots,x_m$ such that
$$y=(c_1 2^{x_1}+\cdots+c_n 2^{x_n})+(c_{n+1}3^{x_{n+1}}+\cdots+c_m 3^{x_m}).$$
The question is whether $Y$ always has natural density zero in $\mathbb Z$, measured on the
symmetric intervals $[-k,k]$.

*References:*
- [mathoverflow/392622](https://mathoverflow.net/questions/392622).
- Asked by [*Christian Schulz*](https://mathoverflow.net/users/216813/christian-schulz).
-/

@[expose] public section

namespace Mathoverflow392622

open Filter Topology

/-- The integers obtained from fixed coefficients $c$ and $d$ by varying the nonnegative
exponents of $2$ and $3$. -/
def values {n m : ℕ} (c : Fin n → ℤ) (d : Fin m → ℤ) : Set ℤ :=
  {y | ∃ (x : Fin n → ℕ) (z : Fin m → ℕ),
    y = (∑ i, c i * 2 ^ x i) + ∑ j, d j * 3 ^ z j}

/-- For every fixed choice of integer coefficients, does the set of values of the corresponding
linear combinations of powers of $2$ and powers of $3$ have natural density zero in $\mathbb Z$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_392622 :
    ∀ (n m : ℕ) (c : Fin n → ℤ) (d : Fin m → ℤ),
      Tendsto
        (fun k : ℕ =>
          ((values c d ∩ Set.Icc (-(k : ℤ)) (k : ℤ)).ncard : ℝ) /
            ((Finset.Icc (-(k : ℤ)) (k : ℤ)).card : ℝ))
        atTop (𝓝 0) := by
  sorry

end Mathoverflow392622
