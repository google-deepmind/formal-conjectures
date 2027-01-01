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
# Conjecture 17.76

by D. MacHale

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.76.

- [Sk26] S. V. Skresanov, *On finite groups with exactly one noncommutator*,
  Siberian Electron. Math. Rep. 23 (2026), no. 1, 603–607,
  [arXiv:2509.17587](https://arxiv.org/abs/2509.17587).
- [HS26] O. Hatem and D. Siniora, *A Group with Exactly One Noncommutator*,
  Int. J. Group Theory 15 (2026), no. 3, 161–167,
  [arXiv:2511.00541](https://arxiv.org/abs/2511.00541).
-/

@[expose] public section

namespace Kourovka.«17.76»

/--
Is there a finite group $G$ with $|G| > 2$ in which exactly one element is not a commutator?

The answer is yes. Skresanov [Sk26] constructs an infinite series of such groups, whose smallest
member has order $16609443840$, and Hatem and Siniora [HS26] find two such groups of order
$368640$.
-/
@[category research solved, question, AMS 20]
theorem kourovka_17_76 :
    ∃ (G : Type) (_ : Group G), Finite G ∧ 2 < Nat.card G ∧ ∃! x : G, x ∉ commutatorSet G := by
  sorry

end Kourovka.«17.76»
