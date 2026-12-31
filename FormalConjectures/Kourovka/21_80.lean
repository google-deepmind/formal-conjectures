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
# Conjecture 21.80

by Y. Lodha, A. Navas

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.80.
- [Ni26] Nilradical, *A finitely generated left-orderable group with two conjugacy classes*,
  [result page](https://nilradical.ai/results/kourovka-21-80/)
  and [Lean proof](https://github.com/alunik/kourovka-lean/blob/cddd1590dcb0baae8061bdd512e913a94aab054f/Kourovka/Problem2180/K2180/Theorem.lean) (2026).
-/

@[expose] public section

namespace Kourovka.«21.80»

/--
Do there exist finitely generated left-orderable groups with only one nontrivial conjugacy class?

A group is left-orderable if it has a linear order such that $a\leqslant b$ implies $ca\leqslant
cb$. D. Osin constructed torsion-free finitely generated groups with only one nontrivial conjugacy
class; see 9.10 in Archive.

The answer is affirmative by [Ni26], with a proof formalized in Lean.
-/
@[category research solved, question, AMS 6 20]
theorem kourovka_21_80 :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ Nontrivial G ∧
      (∀ a b : G, a ≠ 1 → b ≠ 1 → IsConj a b) ∧
        ∃ _ : LinearOrder G, ∀ a b c : G, a ≤ b → c * a ≤ c * b := by
  sorry

end Kourovka.«21.80»
