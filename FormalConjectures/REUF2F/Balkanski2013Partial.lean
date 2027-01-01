/-
Copyright 2027 The Formal Conjectures Authors.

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
# Partial Word DFAs

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Eric Balkanski, F. Blanchet-Sadri, Matthew Kilgore, and B. J. Wyatt.
Origin: [UNCG REU 2012](https://home.uncg.edu/cmp/reu/summer2012/).
Reference: E. Balkanski, F. Blanchet-Sadri, M. Kilgore, and B. J. Wyatt, *Partial word DFAs*,
in CIAA 2013, Lecture Notes in Comput. Sci. **7982**, 36-47.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Balkanski2013Partial
/-- Hole substitution: each hole independently becomes a letter from one fixed subset, while
ordinary letters stay unchanged (Section 1). -/
def holeSubstitution {α : Type} (S : Set α) (L : Language (Option α)) : Language α :=
  {w | ∃ u ∈ L, List.Forall₂ (fun o a ↦ match o with
    | none => a ∈ S
    | some b => a = b) u w}

/-- The minimum partial-word DFA state count, over all hole substitutions and complete DFAs
representing the language (Section 1). -/
def partialStateComplexity {α : Type} (L : Language α) : ℕ :=
  sInf {k | ∃ S : Set α, ∃ M : DFA (Option α) (Fin k),
    holeSubstitution S M.accepts = L}

/-- **Unnumbered conjecture** (Section 4, p. 47). Every count from `n` to `2 ^ n - 1` occurs as
the minimum complete-DFA size of a regular language whose minimum partial-word DFA size is `n`.

The alphabet may vary, and rejecting sink states are counted. -/
@[category research open, AMS 68]
theorem state_complexity_spectrum (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hm : m ≤ 2 ^ n - 1) :
    ∃ k : ℕ, ∃ L : Language (Fin k),
      L.IsRegular ∧ partialStateComplexity L = n ∧
        Nat.card (Set.range L.leftQuotient) = m := by
  sorry

end REUF2F.Balkanski2013Partial
