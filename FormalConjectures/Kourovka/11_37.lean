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
# Problem 11.37

by S. V. Ivanov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.37.
-/

@[expose] public section

namespace Kourovka.«11.37»

/-- The free Burnside group of exponent $n$ on the generating set $X$: the free group on $X$
modulo all $n$-th powers. -/
abbrev Burnside (X : Type) (n : ℕ) : Type :=
  PresentedGroup (Set.range fun v : FreeGroup X => v ^ n)

/--
(a) Can the free Burnside group $B(m, n)$, for any rank $m$ and any exponent $n$, be given by
defining relations of the form $v^n = 1$ such that for every natural divisor $d$ of $n$ distinct
from $n$, the element $v^d$ is nontrivial in $B(m, n)$?

The rank is represented by an arbitrary generating set $X$, which may be infinite. The selected
relations are imposed on the same free generators and must generate the same normal subgroup as
all $n$-th powers.

This is true for odd $n \ge 665$, and for all $n \ge 2^{48}$ divisible by $2^9$.
-/
@[category research open, question, AMS 20]
theorem kourovka_11_37 :
    ∀ (X : Type) (n : ℕ), 0 < n →
      ∃ S : Set (FreeGroup X),
        Subgroup.normalClosure ((fun v : FreeGroup X => v ^ n) '' S) =
          Subgroup.normalClosure (Set.range fun v : FreeGroup X => v ^ n) ∧
        ∀ v ∈ S, ∀ d : ℕ, d ∣ n → d ≠ n →
          PresentedGroup.mk (Set.range fun w : FreeGroup X => w ^ n) (v ^ d) ≠ 1 := by
  sorry

/-- Every element of a free Burnside group of exponent $n$ satisfies $x^n = 1$. -/
@[category test, AMS 20]
theorem burnside_pow_eq_one (X : Type) (n : ℕ) (x : Burnside X n) : x ^ n = 1 := by
  obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective
    (Set.range fun v : FreeGroup X => v ^ n) x
  rw [← map_pow]
  exact PresentedGroup.one_of_mem ⟨v, rfl⟩

end Kourovka.«11.37»
