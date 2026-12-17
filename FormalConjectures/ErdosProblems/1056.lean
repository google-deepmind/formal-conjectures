/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 1056

*Reference:* [erdosproblems.com/1056](https://www.erdosproblems.com/1056)
-/

@[expose] public section

open Nat
namespace Erdos1056

/--
The proposition that the modular product of each of the consecutive intervals equals $1$ modulo $p$,
where intervals are defined by a function specifying the consecutive boundaries.
-/
def AllModProdEqualsOne (p : ℕ) {k : ℕ} (boundaries : Fin (k + 1) → ℕ) : Prop :=
  ∀ i : Fin k,
    (∏ n ∈ Finset.Ico (boundaries i.castSucc) (boundaries (i.castSucc + 1)), n) ≡ 1 [MOD p]

/--
Let $k ≥ 2$. Does there exist a prime $p$ and consecutive intervals $I_1,\dots,I_k$
such that $\prod\limits_{n{\in}I_i}n \equiv 1 \pmod p$ for all $1 \le i \le k$?
-/
@[category research open, question, AMS 11]
theorem erdos_1056 :
    ∀ k ≥ 2, ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (k + 1) → ℕ) (_ : StrictMono boundaries),
    AllModProdEqualsOne p boundaries := by
  sorry

/--
This is problem A15 in Guy's collection [Gu04], where he reports that in a letter in 1979
Erdős observed that $3 * 4 \equiv 5 * 6 * 7 \equiv 1 \mod 11$.
-/
@[category textbook, AMS 11]
theorem erdos_1056.variants.k2 :
    AllModProdEqualsOne 11 ![3, 5, 8] := by
  unfold AllModProdEqualsOne
  decide

/--
Makowski [Ma83] found, for $k=3$:
$2 * 3 * 4 * 5 \equiv 6 * 7 * 8 * 9 * 10 * 11 \equiv 12 * 13 * 14 * 15 \equiv 1 \mod 17$.
-/
@[category textbook, AMS 11]
theorem erdos_1056.variants.k3 :
    AllModProdEqualsOne 17 ![2, 6, 12, 16] := by
  unfold AllModProdEqualsOne
  decide

/--
The next three cases of [Prime Puzzles, Problem 27](https://primepuzzles.net/problems/prob_027.htm).
For $k = 4$ take $p = 23$. For $k = 5,6$ use the first five or all six intervals modulo $71$.
Every interval in these examples has length at least two.
-/
@[category textbook, AMS 11]
theorem erdos_1056.variants.four_to_six (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 6) :
    ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (k + 1) → ℕ) (_ : StrictMono boundaries),
      AllModProdEqualsOne p boundaries := by
  have spaced {m : ℕ} (b : Fin m → ℕ) (h : ∀ i j, i < j → b i + 2 ≤ b j) :
      StrictMono b := by
    intro i j hij
    have := h i j hij
    omega
  interval_cases k
  · refine ⟨23, by decide, ![2, 5, 9, 12, 22], spaced _ (by decide), ?_⟩
    unfold AllModProdEqualsOne
    decide
  · refine ⟨71, by decide, ![8, 10, 20, 52, 62, 64], spaced _ (by decide), ?_⟩
    unfold AllModProdEqualsOne
    decide
  · refine ⟨71, by decide, ![8, 10, 20, 52, 62, 64, 71], spaced _ (by decide), ?_⟩
    unfold AllModProdEqualsOne
    decide

/--
Noll and Simmons asked, more generally, whether there are solutions to
$q_1! \equiv \dots \equiv q_k! \mod p$ for arbitrarily large $k$ (with $q_1 < \dots < q_k$).
-/
@[category research open, question, AMS 11]
theorem erdos_1056.variants.noll_simmons :
    ∀ᶠ k in Filter.atTop,
    ∃ (p : ℕ) (_ : p.Prime) (Q : Fin k → ℕ) (_ : StrictMono Q) (_ : ∀ i, Q i < p),
    ∀ i j : Fin k, (Q i)! ≡ (Q j)! [MOD p] := by
  sorry

end Erdos1056
