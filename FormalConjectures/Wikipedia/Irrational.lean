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
# Open questions on irrationality of numbers

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Irrational_number#Open_questions)
- [OAI26a] OpenAI, *Catalan's constant is irrational*. OpenAI Math Release preprint (2026).
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Catalans-constant-is-irrational-September-24-2026/paper.pdf
-/

@[expose] public section

open Real

local notation "e" => exp 1

-- See also corresponding transcendence conjectures
-- in `FormalConjectures.Wikipedia.SchanuelsConjecture`

namespace Irrational

set_option linter.style.formal_proof_palomar false in
/--
Are $e$ and $\pi$ algebraically independent? Proved by OpenAI's Lean 4 formalisation
(December 2026), independently verified.
-/
@[category research solved, question, AMS 33, formal_proof using lean4 at
  "https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/EulerPi.lean#L18"]
theorem algebraicIndependent_e_pi :
    AlgebraicIndependent ℚ ![e, π] := by
  sorry

/--
Is $e + \pi$ irrational?
-/
@[category research open, question, AMS 33]
theorem irrational_e_plus_pi :
    Irrational (e + π) := by
  sorry

/--
Is $e \pi$ irrational?
-/
@[category research open, question, AMS 33]
theorem irrational_e_times_pi :
    Irrational (e * π) := by
  sorry

/--
Is $e ^ e$ irrational?
-/
@[category research open, question, AMS 33]
theorem irrational_e_to_e :
    Irrational (e ^ e) := by
  sorry

/--
Is $\pi ^ e$ irrational?
-/
@[category research open, question, AMS 33]
theorem irrational_pi_to_e :
    Irrational (π ^ e) := by
  sorry

/--
Is $\pi ^ \pi$ irrational?
-/
@[category research open, question, AMS 33]
theorem irrational_pi_to_pi :
    Irrational (π ^ π) := by
  sorry

/--
Is $\ln(\pi)$ irrational?
-/
@[category research open, question, AMS 33]
theorem irrational_ln_pi :
    Irrational (log π) := by
  sorry

/--
Is the Euler-Mascheroni constant $\gamma$ irrational?
-/
@[category research open, question, AMS 33]
theorem irrational_eulerMascheroniConstant :
    Irrational eulerMascheroniConstant := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Is the Catalan constant $$G = \sum_{n=0}^∞ (-1)^n / (2n + 1)^2 \approx 0.91596$$ irrational?

This was proved by an internal OpenAI model in September 2026 [OAI26a]; see the linked Lean proof.
-/
@[category research solved, question, AMS 11 33, formal_proof using lean4 at
  "https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/Catalan/Results/Conclusions.lean#L11"]
theorem irrational_catalanConstant :
    Irrational catalanConstant := by
  sorry

end Irrational
