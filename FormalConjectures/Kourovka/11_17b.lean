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
# Conjecture 11.17(b)

by R. Brandl

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.17.
-/

@[expose] public section

namespace Kourovka.«11.17b»

/--
The left-normed commutator $[x,{}_{r}y] = [x,y,\ldots,y]$ with $r$ copies of $y$, where
$[x,{}_{0}y] = x$ and $[x,y] = x^{-1}y^{-1}xy$ as in the Notebook.
-/
def engelComm {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => x
  | r + 1 => (engelComm x y r)⁻¹ * y⁻¹ * engelComm x y r * y

/--
$d(G)$ is the least positive integer $d$ such that $G$ satisfies a law
$[x,{}_{r}y]=[x,{}_{r+d}y]$ for some nonnegative integer $r$.

For a finite group the set below is nonempty: the sequence of maps
$(x,y)\mapsto[x,{}_{r}y]$, $r = 0, 1, 2, \ldots$, takes values in the finite set of maps
$G\times G\to G$, and each map determines the next one, so the sequence is eventually periodic.
So `sInf` is the least element.
-/
noncomputable def lawPeriod (G : Type*) [Group G] : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∃ r : ℕ, ∀ x y : G, engelComm x y r = engelComm x y (r + d)}

/--
Let $G$ be a finite group and let $d=d(G)$ be the least positive integer such that $G$
satisfies a law $[x,{}_{r}y]=[x,{}_{r+d}y]$ for some nonnegative integer $r=r(G)$.
b) If $G$ is a nonabelian simple group, does the exponent of $G$ divide $d(G)$?

I have checked part b) for ${\mathbb{A}}_{n}$, $PSL(2,q)$, and a number of sporadic groups.

The hypothesis `∃ x y : G, x * y ≠ y * x` says that $G$ is nonabelian. Part a), on the exponent
of $G/F(G)$, is not stated.
-/
@[category research open, question, AMS 20]
theorem kourovka_11_17b :
    ∀ (G : Type) (_ : Group G), Finite G → IsSimpleGroup G → (∃ x y : G, x * y ≠ y * x) →
      Monoid.exponent G ∣ lawPeriod G := by
  sorry

end Kourovka.«11.17b»
