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
# Conjecture 21.2

by M. Amiri

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v51), Problem 21.2.
-/

@[expose] public section

namespace Kourovka.«21.2»

/--
Let $S$ be a finite simple group, and let $G$ be a finite group for which there exists a
bijection $f:G\to S$ such that $|x|$ divides $|f(x)|$ for all $x\in G$. Must $G$ necessarily be
simple?

Here $|x|$ is the order of the element $x$. A cyclic group of prime order is a finite simple
group. If $S$ is such a group then $|G| = |S|$ is prime, so $G$ is simple.
-/
@[category research open, question, AMS 20]
theorem kourovka_21_2 :
    ∀ (S : Type) (_ : Group S), Finite S → IsSimpleGroup S →
      ∀ (G : Type) (_ : Group G), Finite G →
        (∃ f : G ≃ S, ∀ x : G, orderOf x ∣ orderOf (f x)) → IsSimpleGroup G := by
  sorry

end Kourovka.«21.2»
