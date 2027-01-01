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
# Mathoverflow 447007: Intersection of the middle-third and middle-half Cantor sets

Let $C_{1/3}$ be the middle-third Cantor set, the set of reals in $[0, 1]$ that have a base $3$
expansion using only the digits $0$ and $2$. Let $C_{1/2}$ be the middle-half Cantor set, the set
of reals in $[0, 1]$ obtained by repeatedly removing the open middle half of each interval, so
that $C_{1/2} = C_{1/2} / 4 \cup (3/4 + C_{1/2} / 4)$.

The intersection contains rational numbers such as $0$, $1$ and $1/4$. The question asks whether
$C_{1/3} \cap C_{1/2}$ contains an irrational number. It is listed as problem 7 on R. Kenyon's
open problems page.

*References:*
- [mathoverflow/447007](https://mathoverflow.net/questions/447007)
-/

@[expose] public section

namespace Mathoverflow447007

/-- The order $n$ approximation to the middle-half Cantor set: start from $[0, 1]$ and replace
each interval by its first and last quarters. -/
noncomputable def preMiddleHalfCantorSet : ℕ → Set ℝ
  | 0 => Set.Icc 0 1
  | n + 1 =>
    (· / 4) '' preMiddleHalfCantorSet n ∪ (fun x ↦ (3 + x) / 4) '' preMiddleHalfCantorSet n

/-- The middle-half Cantor set $C_{1/2}$. -/
noncomputable def middleHalfCantorSet : Set ℝ :=
  ⋂ n, preMiddleHalfCantorSet n

/--
Does the intersection of the middle-third Cantor set and the middle-half Cantor set contain an
irrational number?
-/
@[category research open, question, AMS 11 28]
theorem mathoverflow_447007 :
    ∃ x ∈ cantorSet ∩ middleHalfCantorSet, Irrational x := by
  sorry

end Mathoverflow447007
