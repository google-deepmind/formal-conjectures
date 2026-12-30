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
# Mathoverflow 468145

Consider four $n \times n$ matrices $a, b, c, d$ over a finite field $\mathbb{F}_q$
satisfying $ac = ca$, $bd = db$, and $ad - da = cb - bc$.
Is the number of such quadruples a polynomial function of $q$?

*References:*
- [MathOverflow 468145](https://mathoverflow.net/questions/468145)
-/

@[expose] public section

namespace Mathoverflow468145

open Matrix

/--
The number of quadruples of $n \times n$ matrices over the finite field $K$ satisfying
$ac = ca$, $bd = db$ and $ad - da = cb - bc$.
-/
noncomputable def maninCount (n : ℕ) (K : Type*) [Field K] [Fintype K] : ℕ :=
  Nat.card {Q : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K ×
      Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K //
    let (a, b, c, d) := Q
    a * c = c * a ∧ b * d = d * b ∧ a * d - d * a = c * b - b * c}

/--
For each fixed $n$, is the number of such quadruples over a finite field $K$ given by a
polynomial in the cardinality of $K$?
-/
@[category research open, question, AMS 11 15]
theorem mathoverflow_468145 (n : ℕ) :
    ∃ P : Polynomial ℚ, ∀ (K : Type) [Field K] [Fintype K],
      (maninCount n K : ℚ) = P.eval (Fintype.card K : ℚ) := by
  sorry

end Mathoverflow468145
