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
# Problem 17.10

by A. Abdollahi

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.10.
-/

@[expose] public section

open Group

namespace Kourovka.«17.10»

/--
An element $y$ of a group $G$ is a right $4$-Engel element if $[y, {}_4 x] = 1$ for every
$x \in G$.
-/
def IsRightFourEngel {G : Type*} [Group G] (y : G) : Prop :=
  IsRightNEngel 4 y

/--
Is there a group containing a right $4$-Engel element which does not belong to the
Hirsch–Plotkin radical?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_10 :
    ∃ (G : Type) (_ : Group G) (y : G), IsRightFourEngel y ∧ y ∉ hirschPlotkinRadical G := by
  sorry

end Kourovka.«17.10»
