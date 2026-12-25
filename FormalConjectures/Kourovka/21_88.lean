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
# Conjecture 21.88

by D. MacHale

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.88.

- [BdR26] B. Beyer de Ryke, *The solution to Kourovka problem 21.88*,
  [arXiv:2608.03003](https://arxiv.org/abs/2608.03003).
-/

@[expose] public section

namespace Kourovka.«21.88»

/--
Let $k(G)$ be the number of conjugacy classes of a finite group $G$. Is there a finite
non-abelian group $G$ of odd order such that $k(G) / |G| = 1/17$?

The answer is no, by Beyer de Ryke [BdR26, Theorem 1.2]. The notebook marks the problem as
solved and cites this preprint.
-/
@[category research solved, question, AMS 20]
theorem kourovka_21_88 :
    ¬ ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card (ConjClasses G) / Nat.card G = (1 : ℚ) / 17 := by
  sorry

end Kourovka.«21.88»
