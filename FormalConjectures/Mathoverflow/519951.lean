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
# Mathoverflow 519951

For a positive integer $m$, let $C_m$ be the real number obtained by concatenating the decimal
expansions of $1^m,2^m,3^m,\dots$ after the decimal point. Thus $C_1=0.123456789101112\ldots$
is Champernowne's constant and $C_2=0.149162536\ldots$ is Besicovitch's constant.
Are $C_1,C_2,C_3,\dots$ algebraically independent over $\mathbb{Q}$?

*References:*
- [mathoverflow/519951](https://mathoverflow.net/questions/519951), asked by user
  [*COMAE CENTRAL*](https://mathoverflow.net/users/606760/comae-central).
-/

@[expose] public section

namespace Mathoverflow519951

/-- The number of decimal digits in the concatenation of $1^m,\dots,j^m$. -/
def digitCount (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => digitCount m j + (Nat.digits 10 ((j + 1) ^ m)).length

/-- The constant obtained by concatenating the decimal expansions of $1^m,2^m,3^m,\dots$. -/
noncomputable def C (m : ℕ) : ℝ :=
  ∑' j : ℕ, (((j + 1) ^ m : ℕ) : ℝ) / (10 : ℝ) ^ digitCount m (j + 1)

/-- Are the constants $C_1,C_2,C_3,\dots$ algebraically independent over $\mathbb{Q}$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_519951 :
    AlgebraicIndependent ℚ (fun m : ℕ => C (m + 1)) := by
  sorry

/-- The concatenation of $1^2,2^2,3^2,4^2$ has five decimal digits. -/
@[category test, AMS 11]
theorem mathoverflow_519951.test_squares : digitCount 2 4 = 5 := by
  decide +kernel

end Mathoverflow519951
