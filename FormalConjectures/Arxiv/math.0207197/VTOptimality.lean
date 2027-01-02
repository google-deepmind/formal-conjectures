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

/-- Summing the weights of all nonempty suffixes counts each one at its position. -/
private def checksum : List Bool → ℕ
  | [] => 0
  | b :: xs => checksum xs + (b :: xs).count true

/-- Insert a bit after passing exactly $k$ occurrences of the opposite bit. -/
private def restore (b : Bool) : ℕ → List Bool → List Bool
  | 0, xs => b :: xs
  | _ + 1, [] => [b]
  | k + 1, a :: xs => a :: restore b (if a == b then k + 1 else k) xs

/-- Levenshtein's decoder (Sloane, §2). The checksum loss determines the deleted bit
and how many opposite bits precede it. Thus $VT_0(n)$ corrects a single deletion. -/
@[category API, AMS 5 94]
theorem vtZero_corrects (n : ℕ) : CorrectsSingleDeletion (vtZero n) := by
  have formula {m : ℕ} (x : Fin m → Bool) :
      checksum (List.ofFn x) = ∑ i, if x i then i.val + 1 else 0 := by
    induction m with
    | zero => simp [checksum]
    | succ m ih =>
      rw [List.ofFn_succ, checksum, ih, List.count_cons, List.count_ofFn, Fin.sum_univ_succ]
      rw [← Nat.cast_id (Finset.card _), ← Finset.sum_boole, ← add_assoc,
        ← Finset.sum_add_distrib, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      cases x i.succ <;> simp
  have step (a b : Bool) (k : ℕ) (xs : List Bool) :
      restore b (k + if a == b then 0 else 1) (a :: xs) = a :: restore b k xs := by
    cases a <;> cases b <;> cases k <;> simp [restore]
  -- For a deleted zero, d counts ones on the right. For a deleted one,
  -- d exceeds the received weight w by one plus the number of zeros on the left.
  have decode (xs : List Bool) (i : ℕ) (hi : i < xs.length) :
      let ys := xs.eraseIdx i
      let w := ys.count true
      ∃ d ≤ xs.length, checksum xs = checksum ys + d ∧
        ((xs.count true = w ∧ d ≤ w ∧ xs = restore false (w - d) ys) ∨
         (xs.count true = w + 1 ∧ w < d ∧ xs = restore true (d - w - 1) ys)) := by
    induction xs generalizing i with
    | nil => simp at hi
    | cons a xs ih =>
      cases i with
      | zero =>
        refine ⟨(a :: xs).count true, List.count_le_length, rfl, ?_⟩
        cases a <;> simp [restore]
      | succ i =>
        obtain ⟨d, hd, he, h⟩ := ih i (by simpa using hi)
        simp only [List.eraseIdx_cons_succ, List.length_cons, checksum]
        rcases h with ⟨hc, hw, hr⟩ | ⟨hc, hw, hr⟩
        · refine ⟨d, by omega, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
          · simp only [List.count_cons, hc, he]; omega
          · simp only [List.count_cons, hc]
          · exact hw.trans List.count_le_count_cons
          · rw [show (a :: xs.eraseIdx i).count true - d =
                ((xs.eraseIdx i).count true - d) + if a == false then 0 else 1 by
                  cases a <;> simp; omega, step, ← hr]
        · refine ⟨d + 1, by omega, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
          · simp only [List.count_cons, hc, he]; omega
          · simp only [List.count_cons, hc]; omega
          · simp only [List.count_cons]; split <;> omega
          · rw [show d + 1 - (a :: xs.eraseIdx i).count true - 1 =
                (d - (xs.eraseIdx i).count true - 1) + if a == true then 0 else 1 by
                  cases a <;> simp; omega, step, ← hr]
  intro x hx y hy i j h
  obtain ⟨d, hd, he, hr⟩ := decode (List.ofFn x) i (by simp)
  obtain ⟨e, he', hf, hs⟩ := decode (List.ofFn y) j (by simp)
  rw [h] at he hr
  -- Both losses lie in [0, n], so their residues determine them uniquely.
  have hm : checksum (List.ofFn x) ≡ checksum (List.ofFn y) [MOD n + 1] := by
    rw [formula, formula]
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  rw [he, hf] at hm
  simp only [List.length_ofFn] at hd he'
  have hde := (Nat.ModEq.add_left_cancel' _ hm).eq_of_lt_of_lt (by omega) (by omega)
  apply List.ofFn_injective
  grind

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
