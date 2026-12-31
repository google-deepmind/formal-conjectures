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
# Conjecture 19.26

by W. Dicks

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.26.
- [Ni26] Nilradical, *Cosets among products with two representations*,
  [result page](https://nilradical.ai/results/kourovka-19-26/)
  and [Lean proof](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem1926/Hamidoune.lean) (2026).
-/

@[expose] public section

namespace Kourovka.«19.26»

open scoped Pointwise

/--
(Y. O. Hamidoune). Suppose that $A$ and $B$ are finite subsets of a group $G$ such that
$|A|\geqslant 2$ and $|B|\geqslant 2$, and let $A\cdot_{2}B$ denote the set of elements of $G$ which
can be expressed in the form $ab$ for at least two different $(a,b)\in A\times B$. Is it true that
$|A|+|B|-(1/2)|AB|-(1/2)|A\cdot_{2}B|\leqslant\max\{2,|gH|\,:\,H\leqslant G,\;g\in G,\;gH\subseteq
A\cdot_{2}B\}$?

This is proved if $G$ is abelian. The maximum is at least the left-hand side exactly when the
left-hand side is at most $2$ or at most $|H|=|gH|$ for some coset $gH\subseteq A\cdot_2B$.

The answer is affirmative: [Ni26] proves the inequality for arbitrary groups, with a proof
formalized in Lean.
-/
@[category research solved, question, AMS 20]
theorem kourovka_19_26 :
    ∀ (G : Type) (_ : Group G) (_ : DecidableEq G) (A B : Finset G), 2 ≤ A.card → 2 ≤ B.card →
      let A2B := (A * B).filter fun g => 2 ≤ ((A ×ˢ B).filter fun q => q.1 * q.2 = g).card
      let L : ℝ := A.card + B.card - (A * B).card / 2 - A2B.card / 2
      L ≤ 2 ∨ ∃ (H : Subgroup G) (g : G), g • (H : Set G) ⊆ A2B ∧ L ≤ Nat.card H := by
  sorry

end Kourovka.«19.26»
