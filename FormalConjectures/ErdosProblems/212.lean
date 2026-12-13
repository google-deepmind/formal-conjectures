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
# Erdős Problem 212

*References:*
- [erdosproblems.com/212](https://www.erdosproblems.com/212)
- [Ta14] T. Tao, *The Erdős–Ulam problem, varieties of general type, and the Bombieri–Lang
  conjecture*, [blog post](https://terrytao.wordpress.com/2014/12/20/the-erdos-ulam-problem-varieties-of-general-type-and-the-bombieri-lang-conjecture/),
  20 December 2014.
- [Sh18] J. Shaffaf, *A solution of the Erdős–Ulam problem on rational distance sets assuming
  the Bombieri–Lang conjecture*, Discrete Comput. Geom. 60 (2018), 283–293.
- [OAI26] OpenAI, *Vojta's conjecture and strong Bombieri–Lang* (preprint, 11 December 2026,
  not yet refereed), [preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf),
  Lean declaration `OAI.NumberTheory.Vojta.strong_bombieri_lang` in [Main.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Main.lean).
-/

@[expose] public section

namespace Erdos212

/--
Is there a dense subset of ℝ^2 such that all pairwise distances
are rational?

Tao [Ta14] and Shaffaf [Sh18] independently showed that the Bombieri–Lang conjecture
(rational points on a variety of general type over a number field are not Zariski dense)
implies that no such set exists. OpenAI has announced a proof of the strong Bombieri–Lang
conjecture [OAI26] (preprint, not yet refereed), which would give a negative answer.
-/
@[category research open, question, AMS 52]
theorem erdos_212 :
    ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast := by sorry

end Erdos212
