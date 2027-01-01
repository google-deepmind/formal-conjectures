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
# Conjecture 14.76

by L. Pyber

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.76.
-/

@[expose] public section

namespace Kourovka.«14.76»

/--
Does there exist an absolute constant $c$ such that any finite $p$-group $P$ has an abelian
section $A$ satisfying $|A|^{c}>|P|$?

By a result of A. Yu. Olshanskii (Math. Notes, 23 (1978), 183–185) we cannot require $A$ to be a
subgroup. By a result of J. G. Thompson (J. Algebra, 13 (1969), 149–151) the existence of such a
section $A$ would imply the existence of a class $2$ subgroup $H$ of $P$ with $|H|^{c}>|P|$.

An abelian section is $H/N$ with $N\le H\le P$ and $[H,H]\le N$; its order is the index of $N$ in
$H$. The trivial group has no section with $|A|^c>1$, so $P$ is non-trivial. A real constant $c$
can be replaced by a natural number.
-/
@[category research open, question, AMS 20]
theorem kourovka_14_76 :
    ∃ c : ℕ, ∀ (p : ℕ), p.Prime → ∀ (P : Type) (_ : Group P), Finite P → IsPGroup p P →
      1 < Nat.card P → ∃ H N : Subgroup P, N ≤ H ∧
        (∀ x ∈ H, ∀ y ∈ H, x * y * x⁻¹ * y⁻¹ ∈ N) ∧ Nat.card P < N.relIndex H ^ c := by
  sorry

end Kourovka.«14.76»
