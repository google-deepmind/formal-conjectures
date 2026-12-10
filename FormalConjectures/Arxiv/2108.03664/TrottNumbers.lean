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
# On the existence of numbers with matching continued fraction and decimal expansions

*Reference:* [arXiv:2108.03664](https://arxiv.org/abs/2108.03664)
**On the existence of numbers with matching continued fraction and decimal expansions**
by *Pieter Allaart, Stephen Jackson, Taylor Jones, David Lambert*
-/

@[expose] public section

open Filter Topology

namespace Arxiv.«2108.03664»

/-- The `n`-th partial quotient $a_{n+1}$ of the continued fraction $[a_0; a_1, a_2, \dots]$ of
`x`, as a natural number (and `0` if the expansion has fewer terms). -/
noncomputable def partialQuotient (x : ℝ) (n : ℕ) : ℕ :=
  match (GenContFract.of x).partDens.get? n with
  | some a => ⌊a⌋₊
  | none => 0

/-- The finite string of base-`b` digits (most significant first) obtained by writing the first
`N` partial quotients of `x` in base `b` and concatenating them. -/
noncomputable def concatenatedDigits (b : ℕ) (x : ℝ) (N : ℕ) : List ℕ :=
  (List.range N).flatMap fun n => (Nat.digits b (partialQuotient x n)).reverse

/-- The value $(0.d_1 d_2 \dots d_k)_b$ of a finite string of base-`b` digits. -/
noncomputable def fractionValue (b : ℕ) (s : List ℕ) : ℝ :=
  (Nat.ofDigits b s.reverse : ℝ) / (b : ℝ) ^ s.length

/--
A *Trott number* in base `b` is an irrational number $x \in (0, 1)$, so with an infinite
continued fraction $x = [0; a_1, a_2, \dots]$, such that $x = (0.\hat a_1 \hat a_2 \dots)_b$,
where $\hat a_i$ is the string of digits of $a_i$ written in base `b`. Equivalently the values of
the finite concatenations converge to `x`.
-/
def IsTrottNumber (b : ℕ) (x : ℝ) : Prop :=
  Irrational x ∧ x ∈ Set.Ioo 0 1 ∧
    Tendsto (fun N => fractionValue b (concatenatedDigits b x N)) atTop (𝓝 x)

/-- The set $T_b$ of Trott numbers in base `b`. -/
def trottNumbers (b : ℕ) : Set ℝ := {x | IsTrottNumber b x}

/--
**Conjecture** (Allaart, Jackson, Jones, Lambert). The sets of Trott numbers in different bases are
disjoint: no number has matching continued fraction and base-`b` expansions for two different
bases $b \ne b'$. The authors prove this under several sufficient conditions on `b` and `b'`.
-/
@[category research open, AMS 11]
theorem trott_numbers_disjoint (b b' : ℕ) (hb : 2 ≤ b) (hb' : 2 ≤ b') (hne : b ≠ b') :
    trottNumbers b ∩ trottNumbers b' = ∅ := by
  sorry

end Arxiv.«2108.03664»
