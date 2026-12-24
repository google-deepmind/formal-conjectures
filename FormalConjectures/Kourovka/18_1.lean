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
# Conjecture 18.1

by I. M. Isaacs

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.1.

- [Am24] M. Amiri, *On a bijection between a finite group and cyclic group*,
  J. Pure Appl. Algebra 228 (2024), no. 7, 107632,
  [doi:10.1016/j.jpaa.2024.107632](https://doi.org/10.1016/j.jpaa.2024.107632),
  [arXiv:2002.11455](https://arxiv.org/abs/2002.11455).
-/

@[expose] public section

namespace Kourovka.«18.1»

/--
Let $G$ be a group of finite order $n$. Is there always a bijection $f$ from $G$ onto a cyclic
group of order $n$ such that, for every $x \in G$, the order of $x$ divides the order of $f(x)$?

The answer is yes, by Amiri [Am24]. For solvable $G$ an affirmative answer was given by
F. Ladisch in a [MathOverflow answer](https://mathoverflow.net/a/107395).

The cyclic group `H` is not given an order explicitly: since $f$ is a bijection, `H` has the same
order $n$ as $G$.
-/
@[category research solved, question, AMS 20]
theorem kourovka_18_1 :
    ∀ (G : Type) (_ : Group G), Finite G → ∃ (H : Type) (_ : Group H), IsCyclic H ∧
      ∃ f : G → H, Function.Bijective f ∧ ∀ x : G, orderOf x ∣ orderOf (f x) := by
  sorry

end Kourovka.«18.1»
