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
# Mathoverflow 243330: A bound on the Euler exponent of an odd perfect number

By Euler's theorem, every odd perfect number has the form $N=q^k n^2$, where $q$ is a prime
not dividing $n$ and $q\equiv k\equiv 1\pmod 4$. The prime $q$ is called the Euler prime.
The source asks whether $n<q^{k+1}$ implies $k>1$.

*References:*
- [mathoverflow/243330](https://mathoverflow.net/questions/243330).
- [Mathematics Stack Exchange 713035](https://math.stackexchange.com/questions/713035).
- Asked by [*Jose Arnaldo Bebita Dris*](https://mathoverflow.net/users/10365).
-/

@[expose] public section

namespace Mathoverflow243330

/-- If $N=q^k n^2$ is an odd perfect number in Euler form and $n<q^{k+1}$,
does it follow that $k>1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_243330 :
    ∀ N q k n : ℕ, N.Perfect → Odd N → q.Prime →
      q % 4 = 1 → k % 4 = 1 → Nat.Coprime q n →
      N = q ^ k * n ^ 2 → n < q ^ (k + 1) → 1 < k := by
  sorry

end Mathoverflow243330
