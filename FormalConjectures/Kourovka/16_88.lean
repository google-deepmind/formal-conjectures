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
# Problem 16.88

by V. Tolstykh

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.88.
- G. M. Bergman, *Generating infinite symmetric groups*, Bull. London Math. Soc. **38**
  (2006), 429–440.
-/

@[expose] public section

namespace Kourovka.«16.88»

/--
Does there exist a countably infinite group of finite width?

The known infinite groups of finite width, such as infinite symmetric groups and
infinite-dimensional general linear groups, are uncountable.

The answer is negative. Nilradical's result for 18.83 gives every countably infinite group a
generating set $S$ with an element outside the radius-$n$ ball for each $n$. A list of length at
most $n$ in $S \cup S^{-1}$ can be padded with identities to give an element of that ball, so
this $S$ rules out finite width. [Result and proof
record](https://nilradical.ai/results/kourovka-18-83/). The statement is recorded here in negated
form.
-/
@[category research solved, question, AMS 20]
theorem kourovka_16_88 :
    ¬ (∃ (G : Type) (_ : Group G), Countable G ∧ Infinite G ∧ FiniteWidth.HasFiniteGroupWidth G
) := by
  sorry

end Kourovka.«16.88»
