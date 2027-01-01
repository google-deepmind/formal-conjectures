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
# Superpolynomial period lengths of the winning positions in the subtraction game

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: István Miklós and Logan Post.
Origin: [Budapest Semesters in Mathematics 2022](https://www.bsmath.hu/articles.html).
Reference: I. Miklós and L. Post, *Superpolynomial period lengths of the winning positions in the
subtraction game*, Internat. J. Game Theory **53** (2024), 1275-1313;
doi:10.1007/s00182-024-00911-5; arXiv:2312.02426v1.
-/

@[expose] public section

namespace REUF2F.Miklos2024Superpolynomial
/-- The window transition `F` for the moves `{a, b, c}`, appending the outcome of the next
position, with `true` meaning winning (Equations (1)-(2) and Definition 3).

The printed shift coordinates of Equation (3) are read consistently with Equations (1)-(2). -/
def nextState (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (v : Fin c → Bool) : Fin c → Bool :=
  fun i ↦
    if h : i.val + 1 < c then v ⟨i.val + 1, h⟩
    else !(v ⟨c - a, by omega⟩ && v ⟨c - b, by omega⟩ && v ⟨0, by omega⟩)

/-- The outcome sequence of the game with seed `S` (Definition 3).

`S i` is the seed value at position `i - c`, and the outcome at `n` is the last window entry
after `n + 1` transitions. -/
def winningSequence (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (S : Fin c → Bool) (n : ℕ) : Bool :=
  ((nextState a b c ha hab hbc)^[n + 1] S) ⟨c - 1, by omega⟩

/-- **Conjecture 4** (Section 7, p. 35). For moves `a < b < c` with `gcd(a, b, c) = 1`, every
seed yields an eventually periodic outcome sequence with period less than `c ^ 2`.

The least period is encoded as the existence of a positive eventual period below the bound, with
no restriction on the preperiod. -/
@[category research open, AMS 5 91]
theorem conjecture_4 (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcoprime : (a.gcd b).gcd c = 1) (S : Fin c → Bool) :
    ∃ p > 0, p < c ^ 2 ∧ ∃ N, ∀ n ≥ N,
      winningSequence a b c ha hab hbc S (n + p) = winningSequence a b c ha hab hbc S n := by
  sorry

end REUF2F.Miklos2024Superpolynomial
