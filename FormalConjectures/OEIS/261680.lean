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
# Sums of four binary palindromes

Number of ordered quadruples $(u, v, w, x)$ of binary palindromes (see A006995) with
$u + v + w + x = n$.

*References:*
- [A261680](https://oeis.org/A261680)
- [Sums of Palindromes: an Approach via Nested-Word Automata](https://arxiv.org/abs/1706.10206)
  by *Aayush Rajasekaran*, *Jeffrey Shallit*, and *Tim Smith*, arXiv:1706.10206 (2017)
-/

@[expose] public section

namespace OeisA261680

/-- Whether $k$ is a binary palindrome (A006995). -/
def isBinaryPalindrome (k : ℕ) : Bool :=
  (Nat.digits 2 k).reverse == Nat.digits 2 k

/--
The number of ordered quadruples $(u, v, w, x)$ of binary palindromes with $u + v + w + x = n$.
-/
def a (n : ℕ) : ℕ :=
  ∑ u ∈ Finset.range (n + 1),
    ∑ v ∈ Finset.range (n - u + 1),
      ∑ w ∈ Finset.range (n - (u + v) + 1),
        let x := n - (u + v + w)
        if isBinaryPalindrome u &&
           isBinaryPalindrome v &&
           isBinaryPalindrome w &&
           isBinaryPalindrome x
        then 1 else 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 4 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 6 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 8 := by rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 13 := by rfl

/--
Every number is the sum of four binary palindromes, i.e., $a(n) > 0$ for all $n$.
Originally stated as a conjecture on OEIS; proved by Rajasekaran, Shallit, and Smith (2017).
-/
@[category research solved, AMS 11]
theorem conjecture (n : ℕ) : 0 < a n := by
  let B := isBinaryPalindrome
  suffices ∃ x y z t, n = x + y + z + t ∧ B x ∧ B y ∧ B z ∧ B t by
    obtain ⟨x, y, z, t, rfl, hx, hy, hz, ht⟩ := this
    simp only [a, Finset.sum_pos_iff, Finset.mem_range, ← show B = isBinaryPalindrome from rfl]
    exact ⟨x, by omega, y, by omega, z, by omega, by simp [hx, hy, hz, ht]⟩
  by_cases hn : n < 259
  · have h : ∀ m ∈ List.range 259, ∃ x ∈ [231, 189, 165, 107, 93, 63, 9, 7, 5, 1, 0], x ≤ m ∧
        ∃ y ∈ [127, 85, 65, 45, 33, 17, 1, 0], x + y ≤ m ∧ ∃ z ∈ [0, 5, 15, 51], ∃ t ∈ [0, 3],
        m = x + y + z + t ∧ B x ∧ B y ∧ B z ∧ B t := by decide +kernel
    exact (h n (List.mem_range.mpr hn)).elim fun x ⟨_, _, y, _, _, z, _, t, _, e⟩ ↦ ⟨x, y, z, t, e⟩
  let D := Nat.twoStepInduction (motive := fun _ ↦ List (List ℕ)) [[]] [[0], [1]]
    fun _ l _ ↦ [1, 0].flatMap fun i ↦ l.map fun x ↦ i :: (x ++ [i])
  let P := fun k ↦ (D k).map (Nat.ofDigits 2)
  have H {k x} (h : x ∈ P k) : B (2*x + (2*2^k + 1)) ∧ ∀ d ∈ [0, 2*2^k + 1], 2*x + d ∈ P (k+2) := by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    have aux {j a} (ha : a ∈ D j) : a.length = j ∧ a.reverse = a ∧ ∀ i ∈ a, i < 2 := by
      induction j using Nat.twoStepInduction generalizing a
      all_goals simp only [D, Nat.twoStepInduction, List.mem_flatMap, List.mem_map] at ha
      all_goals grind [List.reverse_append, List.reverse_cons]
    obtain ⟨rfl, hr, hi⟩ := aux hl
    have e := Nat.digits_ofDigits 2 (by decide) ((1 :: l) ++ [1]) (by grind) (by simp)
    have f : ∀ i ∈ [0, 1], Nat.ofDigits 2 (i :: (l ++ [i])) ∈ P (l.length + 2) := fun i hi ↦
      List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨i, by grind, List.mem_map.mpr ⟨l, hl, rfl⟩⟩, rfl⟩
    simp [Nat.ofDigits_cons, Nat.ofDigits_append] at e f
    simp [B, isBinaryPalindrome, show 2 * Nat.ofDigits 2 l + (2 * 2^l.length + 1) =
      1 + 2 * (Nat.ofDigits 2 l + 2^l.length) by omega, e, hr, f]
  have core (k : ℕ) : ∀ (b : Bool), ∀ m ∈ List.range ((if b then 128 else 96) * 2^k + 1),
      (if b then 32 else 16) * 2^k ≤ m → ∃ x ∈ P (k+6), x ≤ m ∧ ∃ y ∈ P (k+5), x + y ≤ m ∧
      ∃ z ∈ P (if b then k+6 else k+4), m = x + y + z := by
    induction k using Nat.twoStepInduction
    case more k ih _ =>
      intro b m hm hl
      obtain ⟨i, hi, j, hj, l, hl', hu, hd, he⟩ : ∃ i ∈ [0, 2*2^(k+6)+1], ∃ j ∈ [0, 2*2^(k+5)+1],
          ∃ l ∈ [0, 2*2^(if b then k+6 else k+4)+1], m ≤ i+j+l + (if b then 256 else 192)*2^k ∧
          i+j+l + (if b then 64 else 32)*2^k ≤ m ∧ m % 2 = (i+j+l) % 2 := by
        cases b
        all_goals simp [List.mem_range, pow_add] at hm hl ⊢
        all_goals grind (splits := 32)
      obtain ⟨x, hx, _, y, hy, _, z, hz, e⟩ := ih b ((m - (i+j+l)) / 2) (by grind) (by grind)
      refine ⟨_, (H hx).2 i hi, by omega, _, (H hy).2 j hj, by omega, 2*z + l, ?_, by omega⟩
      simpa [apply_ite (· + 2)] using (H hz).2 l hl'
    all_goals decide +kernel
  let k := ((n - 3) / 256).log2
  have lo : 2^k ≤ (n - 3) / 256 := Nat.log2_self_le (by omega)
  have hi : (n - 3) / 256 < 2^k * 2 := Nat.lt_log2_self
  let b := decide (416 * 2^k + 4 < n)
  obtain ⟨x, hx, _, y, hy, _, z, hz, e⟩ := core k b ((n - 3) / 2 - (if b then 160 else 112) * 2^k)
    (by grind) (by grind)
  have p : ∀ i ∈ [0, 1], B i := by decide +kernel
  refine ⟨_, _, _, (n - 3) % 2, ?_, (H hx).1, (H hy).1, (H hz).1, p _ (by grind)⟩
  grind [pow_add]

end OeisA261680
