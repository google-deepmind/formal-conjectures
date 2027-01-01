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
# MathOverflow 515698

Let $A = \{0,1,4,43,54,71,74,85,98,100\}$ and $B = \{0,2,10,22,34,40,47,55,66,89\}$ be subsets of the cyclic group $\mathbb{Z}/102\mathbb{Z}$ (implemented as `ZMod 102`).
For a shift `s : ZMod 102` we write $A + s$ (resp. $B + s$) for the translate
$\{a + s \mid a \in A\}$ (resp. $\{b + s \mid b \in B\}$).

A family $\mathfrak{F} = \{S_1, \dots, S_{19}\}$ of such translates is **separating** if the map

$x \mapsto \{ i \mid x \in S_i \}$

is injective; equivalently, the 102 subsets $\{ i \mid x \in S_i \}$ of $\{1, \dots, 19\}$
are pairwise distinct.

The question asks whether a separating family of 19 translates exists.

*References:*
- [MathOverflow 515698](https://mathoverflow.net/questions/515698)
-/

@[expose] public section

namespace Mathoverflow515698

/-- The set `A ⊆ ZMod 102`. -/
def A : Finset (ZMod 102) :=
  ({0, 1, 4, 43, 54, 71, 74, 85, 98, 100} : Finset (ZMod 102))

/-- The set `B ⊆ ZMod 102`. -/
def B : Finset (ZMod 102) :=
  ({0, 2, 10, 22, 34, 40, 47, 55, 66, 89} : Finset (ZMod 102))

/-- Translate a finset `C` by `s` using addition in `ZMod 102`. -/
def translate (C : Finset (ZMod 102)) (s : ZMod 102) : Finset (ZMod 102) :=
  C.image (fun x => x + s)

/-- A family of 19 translates of `A` or `B` is separating if the incidence vectors of the
points of `ZMod 102` are pairwise distinct. -/
def IsSeparating (F : Finset (Finset (ZMod 102))) : Prop :=
  (∀ x y : ZMod 102,
      (∀ S ∈ F, (x ∈ S) ↔ (y ∈ S)) → x = y)

/-- Existence of a separating family of 19 translates of `A` or `B` in `ZMod 102`. -/
@[category research open, question, AMS 5]
theorem mathoverflow_515698 :
    ∃ (F : Finset (Finset (ZMod 102))),
      F.card = 19 ∧
        (∀ S ∈ F,
            ∃ (C : Finset (ZMod 102)) (s : ZMod 102),
              (C = A ∨ C = B) ∧ S = translate C s) ∧
        IsSeparating F := by
  sorry

end Mathoverflow515698
