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
# Maximum fraction of rainbow Schur triples

Swaroop Hegde, Hitesh Kumar and Pratibha, *A somewhat sure note on an un-Schur problem*.

*References:*
- [arXiv:2609.18474v1, Problem 1.2](https://arxiv.org/pdf/2609.18474v1#page=3)
-/

@[expose] public section

namespace Arxiv.«2609.18474»

open Filter

/-- The maximum number of ordered pairs of positive integers $(x,y)$ with $x+y\le n$
and $x,y,x+y$ all differently coloured, over three-colourings of $[1,n]$.
Extra values at $0$ and above $n$ do not affect the count. -/
noncomputable def maxRainbow (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ c : ℕ → Fin 3,
    m = (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter fun (x, y) ↦
      x + y ≤ n ∧ c x ≠ c y ∧ c x ≠ c (x + y) ∧ c y ≠ c (x + y)).card}

/-- The empty interval has no Schur triples. -/
@[category test, AMS 5 11]
theorem max_rainbow_zero : maxRainbow 0 = 0 := by
  simp [maxRainbow]

/--
Problem 1.2: in a three-colouring of the first $n$ positive integers, does the
maximum proportion of rainbow Schur triples tend to $9/22$? All $\binom n2$
ordered triples $(x,y,x+y)$ count in the denominator, including those with $x=y$.
-/
@[category research open, question, AMS 5 11]
theorem rainbow_schur :
    Tendsto (fun n : ℕ ↦ (maxRainbow n : ℝ) / n.choose 2) atTop (nhds (9 / 22)) := by
  sorry

end Arxiv.«2609.18474»
