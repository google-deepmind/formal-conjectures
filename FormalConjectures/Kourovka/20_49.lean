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
# Conjecture 20.49

by A. Lucchini

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v50), Problem 20.49.

- [DL13] E. Detomi and A. Lucchini, *Probabilistic generation of finite groups with a unique
  minimal normal subgroup*, J. London Math. Soc. (2), 87, no. 3 (2013), 689–706.
-/

@[expose] public section

namespace Kourovka.«20.49»

/--
Is it true that any finite group contains a $2$-generated subgroup with the same exponent?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_49 :
    ∀ (G : Type) (_ : Group G), Finite G →
      ∃ a b : G, Monoid.exponent (Subgroup.closure {a, b}) = Monoid.exponent G := by
  sorry

/--
Any finite soluble group contains a $2$-generated subgroup with the same exponent.
The notebook records this case as known. It gives no reference for it.
-/
@[category research solved, AMS 20,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000017",
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000291"]
theorem kourovka_20_49.variants.solvable :
    ∀ (G : Type) (_ : Group G), Finite G → Group.IsSolvable G →
      ∃ a b : G, Monoid.exponent (Subgroup.closure {a, b}) = Monoid.exponent G := by
  sorry

/--
Any finite group contains a $3$-generated subgroup with the same exponent [DL13].
-/
@[category research solved, AMS 20]
theorem kourovka_20_49.variants.three_generated :
    ∀ (G : Type) (_ : Group G), Finite G →
      ∃ a b c : G, Monoid.exponent (Subgroup.closure {a, b, c}) = Monoid.exponent G := by
  sorry

end Kourovka.«20.49»
