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
# Mathoverflow 519586: Density of intrinsic three-digit palindromes

Let $A_3$ be the set of positive integers that are three-digit palindromes in some base
$b\ge2$. These are the numbers $r(m^2+1)+sm$ with $m>1$, $0<r<m$ and $0\le s<m$.
The union over $k\ge4$ of the intrinsic $k$-digit palindromes has density zero, but the density
of $A_3$ is unknown.

*References:*
- [mathoverflow/519586](https://mathoverflow.net/questions/519586).
- Asked by [*Lingling Tong*](https://mathoverflow.net/users/520102/lingling-tong).
- [OEIS A060873](https://oeis.org/A060873).
-/

@[expose] public section

namespace Mathoverflow519586

/-- The positive integers whose base-$b$ representation is a three-digit palindrome for some
base $b\ge2$. -/
def intrinsicThreePalindromes : Set ℕ :=
  {n | 0 < n ∧ ∃ b : ℕ, 2 ≤ b ∧
    (Nat.digits b n).length = 3 ∧ (Nat.digits b n).reverse = Nat.digits b n}

/-- Does the set of intrinsic three-digit palindromes have natural density $1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_519586 : intrinsicThreePalindromes.HasDensity 1 := by
  sorry

end Mathoverflow519586
