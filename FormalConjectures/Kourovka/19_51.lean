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
# Problem 19.51

by A. Mann

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.51.
-/

@[expose] public section


namespace Kourovka.«19.51»

/--
A finite group is monomial if each irreducible character of it is induced from a linear
character of some subgroup. The group is normally (subnormally) monomial if each irreducible
character is induced from a linear character of some normal (respectively, subnormal) subgroup.

a) For a given prime $p$, do there exist normally monomial finite $p$-groups of arbitrarily
large derived length?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_51a :
    ∀ p : ℕ, p.Prime → ∀ n : ℕ,
      ∃ (G : Type) (_ : Group G) (_ : Fintype G),
        IsPGroup p G ∧ IsNormallyMonomial G ∧ DerivedLengthGE G n := by
  sorry

/--
b) Do there exist subnormally monomial groups of arbitrarily large nilpotence length?
-/
@[category research open, question, AMS 20]
theorem kourovka_19_51b :
    ∀ n : ℕ,
      ∃ (G : Type) (_ : Group G) (_ : Fintype G),
        IsSubnormallyMonomial G ∧ NilpotenceLengthGE G n := by
  sorry

end Kourovka.«19.51»
