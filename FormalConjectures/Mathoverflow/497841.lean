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
# Mathoverflow 497841

For posets $E$ and $X$, $E^X$ is the set of order-preserving maps from $X$ to $E$, partially ordered
pointwise. A poset is bounded if it has least and greatest elements. The question asks whether, 
given bounded posets $A$, $B$, and $C$ such that every totally-ordered subset of $C$ is finite,
$A^C \cong B^C$ implies $A \cong B$.

*References:*
- [mathoverflow/497841](https://mathoverflow.net/questions/497841), asked by user 
  [*user21820*](https://mathoverflow.net/users/21820/user21820).
-/

@[expose] public section

namespace Mathoverflow497841

/-- The poset of monotone functions from `X` to `E` with the pointwise partial order. -/
abbrev Exp (E X : Type*) [PartialOrder E] [PartialOrder X] : Type _ :=
  { f : X → E // Monotone f }

/-- 
If $A, B$, and $C$ are bounded posets and every totally-ordered subset of $C$ is finite,
does $A^C \cong B^C$ imply $A \cong B$?
-/
@[category research open, question, AMS 06]
theorem mathoverflow_497841 :
    ∀ {A B C : Type*} [PartialOrder A] [OrderBot A] [OrderTop A]
      [PartialOrder B] [OrderBot B] [OrderTop B]
      [PartialOrder C] [OrderBot C] [OrderTop C],
      (∀ s : Set C, IsChain (· ≤ ·) s → s.Finite) →
      Nonempty (Exp A C ≃o Exp B C) →
      Nonempty (A ≃o B) := by
  sorry

end Mathoverflow497841
