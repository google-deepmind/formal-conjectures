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
# Mathoverflow 464357

Guy's problem D18 asks whether there are four squares such that the absolute
difference of every pair is itself a square. MathOverflow 464357 asks for the
status of this problem.

This file covers only Guy's D18 (Q1 of the MathOverflow post), not Q2.

*References:*
- [MathOverflow 464357](https://mathoverflow.net/questions/464357)
- R. K. Guy, *Unsolved Problems in Number Theory*, problem D18.
-/

@[expose] public section

namespace Mathoverflow464357

/-- Are there four distinct positive integers whose squares have pairwise
differences that are all squares? -/
@[category research open, question, AMS 11]
theorem four_squares_pairwise_square_differences :
    ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧
      IsSquare (b ^ 2 - a ^ 2) ∧ IsSquare (c ^ 2 - a ^ 2) ∧ IsSquare (d ^ 2 - a ^ 2) ∧
      IsSquare (c ^ 2 - b ^ 2) ∧ IsSquare (d ^ 2 - b ^ 2) ∧ IsSquare (d ^ 2 - c ^ 2) := by
  sorry

end Mathoverflow464357
