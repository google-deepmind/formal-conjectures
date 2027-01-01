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
# The separating words problem

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Separating_words_problem)

By the reduction described there, it suffices to consider words over a two-letter alphabet.
-/

@[expose] public section

open Asymptotics Filter

namespace SeparatingWords

/-- The DFA `M` separates the words `u` and `v`: it accepts exactly one of them. -/
def Separates {k : ℕ} (M : DFA Bool (Fin k)) (u v : List Bool) : Prop :=
  (u ∈ M.accepts ↔ v ∉ M.accepts)

/-- The least number of states of a DFA that separates `u` and `v`. -/
noncomputable def sepStates (u v : List Bool) : ℕ :=
  sInf {k | ∃ M : DFA Bool (Fin k), Separates M u v}

/-- The worst case of `sepStates` over pairs of distinct words of length $n$. -/
noncomputable def worstSepStates (n : ℕ) : ℕ :=
  sSup {k | ∃ u v : List Bool, u.length = n ∧ v.length = n ∧ u ≠ v ∧ sepStates u v = k}

def separating_words.answer : ℕ → ℝ := sorry

/-- How many states does a DFA need, in the worst case, to separate two distinct words of length
$n$? -/
@[category research open, question value, AMS 68]
theorem separating_words :
    (fun n ↦ (worstSepStates n : ℝ)) =Θ[atTop] separating_words.answer := by
  sorry

end SeparatingWords
