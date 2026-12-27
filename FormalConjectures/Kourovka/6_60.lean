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
# Problem 6.60

by V. P. Shunkov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 6.60.
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 6.59, for the definitions
  of biprimitively finite groups.
-/

@[expose] public section

namespace Kourovka.«6.60»

/--
Do there exist infinite finitely generated simple periodic biprimitively finite groups which
contain both involutions and non-trivial elements of odd order?
-/
@[category research open, question, AMS 20]
theorem kourovka_6_60 :
    ∃ (G : Type) (_ : Group G),
      Infinite G ∧ Group.FG G ∧ IsSimpleGroup G ∧ IsMulTorsion G ∧
        BiprimitivelyFinite.IsBiprimitivelyFinite G ∧
        (∃ x : G, orderOf x = 2) ∧ (∃ y : G, y ≠ 1 ∧ Odd (orderOf y)) := by
  sorry

/--
Do there exist infinite finitely generated simple periodic conjugacy biprimitively finite groups
which contain both involutions and non-trivial elements of odd order?
-/
@[category research open, question, AMS 20]
theorem kourovka_6_60.variants.conjugacy :
    ∃ (G : Type) (_ : Group G),
      Infinite G ∧ Group.FG G ∧ IsSimpleGroup G ∧ IsMulTorsion G ∧
        BiprimitivelyFinite.IsConjugacyBiprimitivelyFinite G ∧
        (∃ x : G, orderOf x = 2) ∧ (∃ y : G, y ≠ 1 ∧ Odd (orderOf y)) := by
  sorry

end Kourovka.«6.60»
