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
# Hat-Guessing on Graphs

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Zhuoer Gu, Yuzu Ido, and Benjamin Przybocki.
Origin: [Stanford SURIM](https://surim.stanford.edu/publications/combinatorics/hat-guessing-graphs).
Reference: Z. Gu, Y. Ido, and B. Przybocki, *Hat-Guessing on Graphs*, Stanford SURIM report, 2020.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Gu2020Hat
open SimpleGraph Finset

/-- A guessing strategy for vertex `v` in the `q`-color hat-guessing game on `G`. -/
structure HatStrategy {V : Type*} (G : SimpleGraph V) (q : ℕ) (v : V) where
  /-- The guess for `v`'s hat color, given a hat assignment. -/
  guess : (V → Fin q) → Fin q
  /-- The guess depends only on the colors of `v`'s neighbors. -/
  locality : ∀ h₁ h₂ : V → Fin q,
    (∀ w, G.Adj v w → h₁ w = h₂ w) → guess h₁ = guess h₂

/-- The graph `G` is hat-guessable with `q` colors: a winning strategy profile exists. The
conjunct `0 < q` records the source convention that the color set is nonempty. -/
def HatGuessable {V : Type*} (G : SimpleGraph V) (q : ℕ) : Prop :=
  0 < q ∧ ∃ s : (v : V) → HatStrategy G q v,
    ∀ h : V → Fin q, ∃ v, (s v).guess h = h v

/-- **Conjecture 3.8**. For `n ≥ 3`, the hat-guessing number satisfies `HG(K_{n,n}) ≤ n`.

The best previously known bound is `HG(K_{n,n}) ≤ n + 1` (Gadouleau–Georgiou). -/
@[category research open, AMS 5 91]
theorem conjecture_knn_upper_bound (n : ℕ) (hn : 3 ≤ n) (r : ℕ) (hr : 0 < r)
    (hG : HatGuessable (completeBipartiteGraph (Fin n) (Fin n) : SimpleGraph (Fin n ⊕ Fin n)) r) :
    r ≤ n := by
  sorry

end REUF2F.Gu2020Hat
