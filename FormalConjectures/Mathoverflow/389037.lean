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
# Mathoverflow 389037: Permutations whose cyclic sum of powers is a square

Zhi-Wei Sun conjectured that for every integer $n>3$ there is a permutation $\tau$ of
$\{1,\ldots,n\}$ such that
$$\tau(1)^{\tau(2)}+\cdots+\tau(n-1)^{\tau(n)}+\tau(n)^{\tau(1)}$$
is a square. No such permutation exists for $n=2$ or $n=3$.

*References:*
- [mathoverflow/389037](https://mathoverflow.net/questions/389037).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A342965](https://oeis.org/A342965).
-/

@[expose] public section

namespace Mathoverflow389037

/-- Is it true that for every $n>3$ there is a permutation $\tau$ of $\{1,\ldots,n\}$ such that
$\tau(1)^{\tau(2)}+\cdots+\tau(n-1)^{\tau(n)}+\tau(n)^{\tau(1)}$ is a square?
Here $\tau$ permutes $\{0,\ldots,n-1\}$, and $i$ represents $i+1$. -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_389037 :
    ∀ n : ℕ, 3 < n → ∃ τ : Equiv.Perm (Fin n),
      IsSquare (∑ i : Fin n, ((τ i).val + 1) ^ ((τ (finRotate n i)).val + 1)) := by
  sorry

end Mathoverflow389037
