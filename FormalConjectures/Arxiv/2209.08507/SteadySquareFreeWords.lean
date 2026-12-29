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
# Extensions and reductions of square-free words

*Reference:* [arXiv:2209.08507](https://arxiv.org/abs/2209.08507)
**Extensions and reductions of square-free words**
by *Michał Dębski, Jarosław Grytczuk, Bartłomiej Pawlik*
-/

@[expose] public section

namespace Arxiv.«2209.08507»

/-- A word is square-free if it has no nonempty factor of the form `XX`. -/
def IsSquareFreeWord {α : Type*} (w : List α) : Prop :=
  ∀ u : List α, u ≠ [] → ¬ (u ++ u) <:+: w

/-- A square-free word is steady if it remains square-free after deleting any single letter. -/
def IsSteady {α : Type*} (w : List α) : Prop :=
  IsSquareFreeWord w ∧ ∀ i : ℕ, IsSquareFreeWord (w.eraseIdx i)

/--
**Conjecture 1.** For every sequence of alphabets $A_0, A_1, \dots$ of size $4$ and every $n$, there
is a steady word $w_0 w_1 \cdots w_{n-1}$ with $w_i \in A_i$ for all $i < n$.

The paper proves this when every alphabet has at least $7$ letters, and also that there are
infinitely many steady words over one fixed alphabet of size $4$. Symbols are taken from
$\mathbb{N}$ without loss of generality, since the alphabets are arbitrary finite sets.
-/
@[category research open, AMS 5 68]
theorem steady_words_from_lists (A : ℕ → Finset ℕ) (hA : ∀ i, (A i).card = 4) (n : ℕ) :
    ∃ w : List ℕ, w.length = n ∧ (∀ (i : ℕ) (h : i < w.length), w[i] ∈ A i) ∧ IsSteady w := by
  sorry

end Arxiv.«2209.08507»
