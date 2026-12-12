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
# Optimality of the Varshamov–Tenengolts code

The code $VT_0(n)$ consists of the binary words of length $n$ whose sum of positions
occupied by ones is divisible by $n+1$. Sloane conjectures that it is a largest binary
code of its length that corrects a single deletion at an unknown position.

* [N. J. A. Sloane, *On Single-Deletion-Correcting Codes*](https://arxiv.org/abs/math/0207197),
  Definitions 1.1 and 2.1 and Conjecture 2.6.
* [K. Nakasho, M. Hagiwara, A. Anderson and J. B. Nation](https://arxiv.org/abs/2309.14736)
  establish optimality at length eleven.
-/

@[expose] public section

namespace Arxiv.«math.0207197»

/-- The checksum uses positions $1,\ldots,n$, so coordinate $i$ has weight $i+1$. -/
def vtZero (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x ↦ (∑ i : Fin n, if x i then i.val + 1 else 0) % (n + 1) = 0

/-- A common result of deleting one bit from each of two codewords determines the same
original word, even when the two deleted positions differ. -/
def CorrectsSingleDeletion {n : ℕ} (C : Finset (Fin n → Bool)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ i j : Fin n,
    (List.ofFn x).eraseIdx i.val = (List.ofFn y).eraseIdx j.val → x = y

/-- The all-zero word has checksum zero at every length. -/
@[category API, AMS 5 94]
theorem zero_mem_vtZero (n : ℕ) : (fun _ ↦ false) ∈ vtZero n := by
  simp [vtZero]

/-- The empty word is the only word at length zero. -/
@[category test, AMS 5 94]
theorem vtZero_card_zero : (vtZero 0).card = 1 := by
  decide +kernel

/-- At length one both binary words would yield the empty list after one deletion. -/
@[category test, AMS 5 94]
theorem vtZero_one : vtZero 1 = {![false]} := by
  decide +kernel

/-- Sloane's length-three example has words $000$ and $101$. -/
@[category test, AMS 5 94]
theorem vtZero_three : vtZero 3 = {![false, false, false], ![true, false, true]} := by
  decide +kernel

/-- The checksum of $11011$ is $12$, a multiple of $6$. -/
@[category test, AMS 5 94]
theorem mem_vtZero_five : ![true, true, false, true, true] ∈ vtZero 5 := by
  decide +kernel

/-- Repeated deletion outputs from $000$ are harmless. -/
@[category test, AMS 5 94]
theorem vtZero_three_corrects : CorrectsSingleDeletion (vtZero 3) := by
  unfold CorrectsSingleDeletion
  decide +kernel

/-- Deleting the last bit of $01$ or the first bit of $10$ gives the same word $0$. -/
@[category test, AMS 5 94]
theorem crossed_deletions : ¬ CorrectsSingleDeletion {![false, true], ![true, false]} := by
  unfold CorrectsSingleDeletion
  decide +kernel

/-- Sloane's Conjecture 2.6. For every $n$, $VT_0(n)$ corrects a single deletion and
has at least as many words as every binary code of length $n$ with this property. -/
@[category research open, AMS 5 94]
theorem vtZero_optimal (n : ℕ) :
    CorrectsSingleDeletion (vtZero n) ∧
      ∀ C : Finset (Fin n → Bool), CorrectsSingleDeletion C → C.card ≤ (vtZero n).card := by
  sorry

end Arxiv.«math.0207197»
