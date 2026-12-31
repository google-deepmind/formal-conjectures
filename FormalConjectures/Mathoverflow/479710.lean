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
# Mathoverflow 479710: Existence of the density of ones in the Ehrenfeucht–Mycielski sequence

The Ehrenfeucht–Mycielski sequence starts with $0$. Each subsequent bit is obtained by finding
the longest suffix of the current word that occurs earlier in the word (allowing the empty
suffix), and taking the complement of the bit following the most recent such occurrence.
It is conjectured that the density of ones is $\frac{1}{2}$. This file asks the weaker question
of whether the density exists.

*References:*
- [mathoverflow/479710](https://mathoverflow.net/questions/479710).
- [OEIS A038219](https://oeis.org/A038219).
- [Wikipedia](https://en.wikipedia.org/wiki/Ehrenfeucht%E2%80%93Mycielski_sequence).
- A. Ehrenfeucht and J. Mycielski, *A pseudorandom sequence: how random is it?*,
  Amer. Math. Monthly 99 (1992), 373–375.
- Asked by [*Dominic van der Zypen*](https://mathoverflow.net/users/8628/dominic-van-der-zypen).
-/

@[expose] public section

namespace Mathoverflow479710

/-- The suffix of length $l$ of $w$ occurs at position $j$, and the bit following that occurrence
is also a bit of $w$. -/
def OccursEarlier (w : List ℕ) (l j : ℕ) : Prop :=
  j + l < w.length ∧ (w.drop j).take l = w.drop (w.length - l)

instance (w : List ℕ) (l j : ℕ) : Decidable (OccursEarlier w l j) := by
  unfold OccursEarlier
  infer_instance

/-- The length of the longest suffix of $w$ that occurs earlier in $w$. -/
def longestSuffix (w : List ℕ) : ℕ :=
  Nat.findGreatest (fun l => ∃ j < w.length, OccursEarlier w l j) w.length

/-- The starting position of the most recent earlier occurrence of the longest such suffix. -/
def latestOccurrence (w : List ℕ) : ℕ :=
  Nat.findGreatest (fun j => OccursEarlier w (longestSuffix w) j) w.length

/-- The prefix of length $n+1$ of the Ehrenfeucht–Mycielski sequence. -/
def emPrefix : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let w := emPrefix n
    w ++ [1 - w.getD (latestOccurrence w + longestSuffix w) 0]

/-- The Ehrenfeucht–Mycielski sequence, indexed from $0$. -/
def em (n : ℕ) : ℕ :=
  (emPrefix n).getD n 0

/-- The first twelve bits of the Ehrenfeucht–Mycielski sequence. -/
@[category test, AMS 5]
theorem emPrefix_eleven : emPrefix 11 = [0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1] := by
  decide

/-- The proportion of ones among the first $n+1$ bits of the Ehrenfeucht–Mycielski sequence. -/
noncomputable def oneDensity (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), (em i : ℝ)) / (n + 1 : ℝ)

/-- Do the limit inferior and limit superior of the proportion of ones in the
Ehrenfeucht–Mycielski sequence agree? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_479710 :
    Filter.liminf oneDensity Filter.atTop = Filter.limsup oneDensity Filter.atTop := by
  sorry

end Mathoverflow479710
