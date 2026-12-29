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
# Insertion covering codes over large alphabets

* C. Xie, Y. Sun and G. Ge,
  [New bounds for covering codes under insertions or deletions](https://arxiv.org/abs/2606.15379),
  Sections I, IV and VII.
-/

@[expose] public section

namespace Arxiv.«2606.15379»

open Filter

/-- Every target contains a codeword as a subsequence. The strictly increasing
map picks the positions remaining after the $R$ inserted symbols are removed. -/
def IsInsertionCover {q n : ℕ} (R : ℕ) (C : Finset (Fin n → Fin q)) : Prop :=
  ∀ y : Fin (n + R) → Fin q, ∃ f : Fin n → Fin (n + R), StrictMono f ∧ y ∘ f ∈ C

/-- Taking all words works by keeping the first $n$ positions of each target. -/
@[category test, AMS 5 94]
theorem univ_isInsertionCover (q n R : ℕ) :
    IsInsertionCover R (Finset.univ : Finset (Fin n → Fin q)) := by
  intro y
  exact ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => h, Finset.mem_univ _⟩

/-- A constant target forces the corresponding constant codeword. -/
@[category test, AMS 5 94]
theorem constant_mem {q n R : ℕ} {C : Finset (Fin n → Fin q)}
    (h : IsInsertionCover R C) (a : Fin q) : (fun _ : Fin n => a) ∈ C := by
  obtain ⟨f, _, hf⟩ := h (fun _ => a)
  exact hf

/-- The minimum size $I(q,n,R)$ of an insertion covering code. -/
noncomputable def insertionCoveringNumber (q n R : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ C : Finset (Fin n → Fin q), IsInsertionCover R C ∧ C.card = m}

/-- The limiting density as a function of word length and insertion radius. -/
def insertion_density.answer : ℕ → ℕ → ℝ := sorry

/-- Determine the leading constant for insertion covers as the alphabet grows,
with word length and radius fixed. This is the large-alphabet case of the second
open problem in [Xie, Sun and Ge, §VII](https://arxiv.org/pdf/2606.15379#page=13).
Theorem IV.1 gives a positive lower bound on this scale. -/
@[category research open, question value, AMS 5 94]
theorem insertion_density (n R : ℕ) (hn : 0 < n) (hR : 0 < R) :
    Tendsto (fun q : ℕ => (insertionCoveringNumber q n R : ℝ) / (q : ℝ) ^ n)
      atTop (nhds (insertion_density.answer n R)) := by
  sorry

end Arxiv.«2606.15379»
