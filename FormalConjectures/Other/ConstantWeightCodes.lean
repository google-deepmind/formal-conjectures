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
# Binary constant weight codes

$A(n, d, w)$ is the largest size of a set of binary words of length $n$ in which every word has
exactly $w$ ones and any two distinct words differ in at least $d$ positions. Exact values are
known only for small parameters. Brouwer's table lists the best known lower and upper bounds.

*References:*
- [Br] Brouwer, A. E., *Bounds for binary constant weight codes*.
  https://aeb.win.tue.nl/codes/Andw.html
- [BSSS90] Brouwer, A. E., Shearer, J. B., Sloane, N. J. A. and Smith, W. D.,
  *A new table of constant weight codes*. IEEE Trans. Inform. Theory 36 (1990), 1334--1380.
- [BBMOS78] Best, M. R., Brouwer, A. E., MacWilliams, F. J., Odlyzko, A. M. and Sloane, N. J. A.,
  *Bounds for binary codes of length less than 25*. IEEE Trans. Inform. Theory 24 (1978), 81--93.
-/

@[expose] public section

namespace ConstantWeightCodes

/--
`C` is a binary constant weight code with length $n$, minimum distance at least $d$ and
weight $w$: every word of `C` has exactly $w$ ones, and any two distinct words of `C` have
Hamming distance at least $d$.
-/
def IsConstantWeightCode (n d w : ℕ) (C : Finset (Fin n → Bool)) : Prop :=
  (∀ x ∈ C, (Finset.univ.filter fun i ↦ x i = true).card = w) ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

/--
$A(n, d, w)$: the largest size of a binary constant weight code with length $n$, minimum
distance $d$ and weight $w$. The set of sizes contains $0$ (the empty code) and is bounded
by $2^n$, so the supremum is attained.
-/
noncomputable def A (n d w : ℕ) : ℕ :=
  sSup {k | ∃ C, IsConstantWeightCode n d w C ∧ C.card = k}

/-- The four words $111000, 100110, 010101, 001011$ form a code that shows $A(6, 4, 3) \ge 4$. -/
@[category test, AMS 5 94]
theorem isConstantWeightCode_6_4_3 :
    IsConstantWeightCode 6 4 3
      {![true, true, true, false, false, false], ![true, false, false, true, true, false],
        ![false, true, false, true, false, true], ![false, false, true, false, true, true]} := by
  unfold IsConstantWeightCode
  decide +kernel

def A_32_12_15.answer : ℕ := sorry

/--
Determine $A(32, 12, 15)$.

As of December 2026, [Br] lists $646 \le A(32, 12, 15) \le 2511$. The lower bound rose from
$572$ to $646$ during 2026.
-/
@[category research open, question value, AMS 5 94]
theorem A_32_12_15 : A 32 12 15 = A_32_12_15.answer := by
  sorry

def A_24_6_12.answer : ℕ := sorry

/--
Determine $A(24, 6, 12)$.

[BSSS90] claims $A(24, 6, 12) \ge 5616$, but that code was not published and is lost [Br].
As of December 2026, [Br] lists $5716 \le A(24, 6, 12) \le 15906$.
-/
@[category research open, question value, AMS 5 94]
theorem A_24_6_12 : A 24 6 12 = A_24_6_12.answer := by
  sorry

/--
Is $A(18, 6, 6) \ge 144$?

[BBMOS78] claims $A(18, 6, 6) \ge 144$, but no such code could be reconstructed [Br].
As of December 2026, [Br] lists $133 \le A(18, 6, 6) \le 183$.
-/
@[category research open, question, AMS 5 94]
theorem A_18_6_6_ge_144 : 144 ≤ A 18 6 6 := by
  sorry

end ConstantWeightCodes
