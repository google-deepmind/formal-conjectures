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
# Mathoverflow 191547: Is $\{\lfloor n^{3/2} \rfloor\}$ a basis of order 3?

A set of integers is a basis of order $h$ if every nonnegative integer is a sum of $h$ not
necessarily distinct elements of the set. Let $S = \{\lfloor n^{3/2} \rfloor : n \in \mathbb{N}\}$,
which begins $0, 1, 2, 5, 8, 11, 14, 18, 22, \ldots$. The set $S$ is not a basis of order $2$,
since $17$ is not a sum of two elements of $S$. The question asks whether $S$ is a basis of
order $3$.

More generally, for $\alpha > 1$ let $S(\alpha) = \{\lfloor n^\alpha \rfloor : n \in \mathbb{N}\}$.
Konyagin proved that every large integer is a sum of two elements of $S(\alpha)$ for
$\alpha < 3/2$.

*References:*
- [mathoverflow/191547](https://mathoverflow.net/questions/191547)
-/

@[expose] public section

namespace Mathoverflow191547

/-- The set $S = \{\lfloor n^{3/2} \rfloor : n \in \mathbb{N}\}$. -/
noncomputable def S : Set ℕ :=
  Set.range fun n : ℕ => ⌊(n : ℝ) ^ (3 / 2 : ℝ)⌋₊

/-- Is $S = \{\lfloor n^{3/2} \rfloor : n \in \mathbb{N}\}$ a basis of order $3$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_191547 : S.IsAddBasisOfOrder 3 := by
  sorry

end Mathoverflow191547
