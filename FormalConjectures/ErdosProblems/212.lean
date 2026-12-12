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
  conjecture*, blog post, 20 December 2014,
  https://terrytao.wordpress.com/2014/12/20/the-erdos-ulam-problem-varieties-of-general-type-and-the-bombieri-lang-conjecture/
- [Sh18] J. Shaffaf, *A solution of the Erdős–Ulam problem on rational distance sets assuming
  the Bombieri–Lang conjecture*, Discrete Comput. Geom. 60 (2018), 283–293.
- [Pa17] H. Pasten, *Definability of Frobenius orbits and a result on rational distance sets*,
  Monatsh. Math. 182 (2017), 99–126.
- [OAI26a] OpenAI, *Vojta's conjecture and strong Bombieri–Lang* (preprint, 11 December 2026,
  not yet refereed), https://github.com/openai/math (commit 0a7d702), Lean declaration
  `OAI.NumberTheory.Vojta.strong_bombieri_lang`.
- [OAI26b] OpenAI, *The abc conjecture* (preprint, 11 December 2026, not yet refereed),
  https://github.com/openai/math (commit 0a7d702), Lean declaration `OAI.NumberTheory.ABC.abc`.
-/

@[expose] public section

namespace Erdos212

/--
Is there a dense subset of ℝ^2 such that all pairwise distances
are rational?

No. Tao [Ta14] and Shaffaf [Sh18] independently showed that the Bombieri–Lang conjecture
(rational points on a variety of general type over a number field are not Zariski dense)
implies that no such set exists. The strong Bombieri–Lang conjecture, which implies this form,
was proved by OpenAI in December 2026 [OAI26a]. Pasten [Pa17] showed by a different method that
the abc conjecture also implies a negative answer; abc was also proved by OpenAI in
December 2026 [OAI26b].
-/
@[category research solved, question, AMS 52]
theorem erdos_212 :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast := by sorry

end Erdos212
