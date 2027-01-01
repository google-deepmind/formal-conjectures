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
# Conjecture 18.4(a)

by B. Amberg

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.4.
-/

@[expose] public section

namespace Kourovka.«18.4a»

/--
(A. Rhemtulla, S. Sidki). Is a group of the form $G=ABA$ with cyclic subgroups $A$ and $B$ always
soluble? (This is known to be true if $G$ is finite.)

With $A=\langle a\rangle$ and $B=\langle b\rangle$, every element of $G$ is $a^{i}b^{j}a^{k}$ with
integers $i,j,k$. Part (b), where $A$ and $B$ are also conjugate, is not stated here.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_4a :
    ∀ (G : Type) (_ : Group G) (a b : G),
      (∀ g : G, ∃ i j k : ℤ, g = a ^ i * b ^ j * a ^ k) → Group.IsSolvable G := by
  sorry

end Kourovka.«18.4a»
