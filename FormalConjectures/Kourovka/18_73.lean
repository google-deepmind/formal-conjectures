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
# Problem 18.73

by A. Yu. Olshanskii

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.73.
-/

@[expose] public section

namespace Kourovka.«18.73»

/--
Does every finitely generated solvable group of derived length $l \geqslant 2$ embed into a
$2$-generated solvable group of derived length $l + 1$?

It is known that any countable solvable group of derived length $l$ whose abelianization is free
abelian, and any finitely generated solvable group of derived length $l$ with torsion-free
abelianization, embeds in a $2$-generated solvable group of derived length $l + 1$, and that any
finitely generated solvable group of derived length $l$ embeds in a $4$-generated solvable group
of derived length $l + 1$ (V. A. Roman'kov, Proc. Amer. Math. Soc., 149 (2021), 4133--4143).

This file states part (a). Part (b) has been solved and is not stated here.

The answer is affirmative. Nilradical's pinned theorem
$\texttt{Embedding1873.kourovka\_18\_73a}$ covers every finitely generated solvable group of exact
derived length $l \geq 2$: it gives a two-generated group of exact derived length $l+1$ and embeds
the original group into its commutator subgroup, which implies the embedding stated here. [Result
and verification record](https://nilradical.ai/results/kourovka-18-73a/).
-/
@[category research solved, question, AMS 20]
theorem kourovka_18_73 :
    ∀ (l : ℕ), 2 ≤ l → ∀ (G : Type) (_ : Group G), Group.FG G → Group.IsSolvable G →
      Group.derivedLength G = l →
      ∃ (H : Type) (_ : Group H), Group.IsSolvable H ∧ Group.derivedLength H = l + 1 ∧
        (∃ x y : H, Subgroup.closure ({x, y} : Set H) = ⊤) ∧
        ∃ φ : G →* H, Function.Injective φ := by
  sorry

end Kourovka.«18.73»
