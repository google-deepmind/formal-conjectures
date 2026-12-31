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
# Conjecture 13.44

by I. V. Protasov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.44.
- [Ni26] Nilradical, *Four colours need five translates*,
  [result page](https://nilradical.ai/results/kourovka-13-44/)
  and [Lean proof](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem1344/Protasov/Notebook.lean) (2026).
-/

@[expose] public section

namespace Kourovka.«13.44»

/--
For any partition of an arbitrary group $G$ into finitely many subsets
$G=A_{1}\cup\cdots\cup A_{n}$, there exists a subset of the partition $A_{i}$ and a finite subset
$F\subseteq G$, such that $G=A_{i}^{-1}A_{i}F$ (I. V. Protasov, Siberian Math. J., 34, no. 5 (1993),
938–952). Can the subset $F$ always be chosen so that $|F|\leqslant n$? This is true for amenable
groups.

The partition is given by a surjective colouring $c : G \to \{0,\dots,n-1\}$, so all $n$ parts are
non-empty, and $A_i=c^{-1}(i)$.

The answer is negative by [Ni26]: the free group of countably infinite rank has a partition into
$n=4$ non-empty parts such that $A_{i}^{-1}A_{i}F\neq G$ for every part $A_i$ and every $F$ with
$|F|\leqslant 4$. The proof is formalized in Lean.
-/
@[category research solved, question, AMS 20]
theorem kourovka_13_44 :
    ¬ ∀ (G : Type) (_ : Group G) (n : ℕ) (c : G → Fin n), Function.Surjective c →
      ∃ (i : Fin n) (F : Finset G), F.card ≤ n ∧
        ∀ g : G, ∃ a b f : G, c a = i ∧ c b = i ∧ f ∈ F ∧ g = a⁻¹ * b * f := by
  sorry

end Kourovka.«13.44»
