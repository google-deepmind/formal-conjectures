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
# Conjecture 15.3

by I. M. Isaacs

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.3.
-/

@[expose] public section

namespace Kourovka.«15.3»

open CategoryTheory

/--
Let $\alpha$ and $\beta$ be faithful non-linear irreducible characters of a finite group $G$.
There are non-solvable groups $G$ giving examples when the product $\alpha\beta$ is again an
irreducible character (for some of such $\alpha,\beta$). One example is $G=SL_{2}(5)$ with two
irreducible characters of degree 2. In (I. Zisser, Israel J. Math., 84, no. 1–2 (1993),
147–151) it is proved that such an example exists in an alternating group ${\mathbb{A}}_{n}$ if
and only if $n$ is a square exceeding $4$. But do solvable examples exist? Evidence (but no
proof) that they do not is given in (I. M. Isaacs, J. Algebra, 223, no. 2 (2000), 630–646).

Irreducible characters are the characters of simple objects of `FDRep ℂ G`. A complex character
is faithful exactly when the representation is injective, and it is non-linear when its degree
is greater than $1$.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_3 :
    ∃ (G : Type) (_ : Group G), Finite G ∧ Group.IsSolvable G ∧
      ∃ V W U : FDRep ℂ G, Simple V ∧ Simple W ∧ Simple U ∧
        Function.Injective V.ρ ∧ Function.Injective W.ρ ∧
        1 < Module.finrank ℂ V ∧ 1 < Module.finrank ℂ W ∧
        U.character = V.character * W.character := by
  sorry

end Kourovka.«15.3»
