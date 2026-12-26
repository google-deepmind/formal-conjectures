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
# Problem 18.107

by A. Jaikin-Zapirain

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.107.
-/


@[expose] public section

namespace Kourovka.«18.107»

/--
Is there a finitely generated infinite residually finite $p$-group such that every subgroup of
infinite index is cyclic?

The answer is known to be negative for $p = 2$. Note that in (M. Ershov, A. Jaikin-Zapirain,
J. Reine Angew. Math., 677 (2013), 71--134) it is shown that for every prime $p$ there is a
finitely generated infinite residually finite $p$-group such that every finitely generated
subgroup of infinite index is finite. A subgroup has infinite index exactly when its index,
as a natural number, is $0$.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_107 :
    ∃ (p : ℕ) (_ : p.Prime) (G : Type) (_ : Group G),
      Group.FG G ∧ Infinite G ∧ Group.ResiduallyFinite G ∧ IsPGroup p G ∧
      ∀ H : Subgroup G, H.index = 0 → IsCyclic H := by
  sorry

end Kourovka.«18.107»
