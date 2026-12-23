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
# Conjecture 21.47

by F. Fournier-Facio

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.47.
-/

@[expose] public section

namespace Kourovka.«21.47»

/--
(Well-known problem). Does there exist a finitely presented group $G$ such that $G\cong G\times H$
for some non-trivial group $H$? The first finitely generated example was constructed in (J. M. Tyrer
Jones, J. Austral. Math. Soc., 17 (1974), 174–196). A finitely presented group that surjects onto
its own direct square was constructed in (G. Baumslag, C. F. Miller, III, Bull. London Math. Soc.,
20, no. 3 (1988), 239–244).
-/
@[category research open, question, AMS 20]
theorem kourovka_21_47 :
    ∃ (G H : Type) (_ : Group G) (_ : Group H),
      Group.IsFinitelyPresented G ∧ Nontrivial H ∧ Nonempty (G ≃* G × H) := by
  sorry

end Kourovka.«21.47»
