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
# Embedding dimension gaps in sparse codes

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: R. Amzi Jeffs, Henry Siegel, David Staudinger, and Yiqing Wang.
Origin: [Carnegie Mellon University SEMS
2023](https://www.cmu.edu/mcs/news-events/2023/1018-sems-program).
Reference: R. A. Jeffs, H. Siegel, D. Staudinger, and Y. Wang, *Embedding dimension gaps in
sparse codes*, Involve **19** (2026), 405-422; arXiv:2309.14862.
-/

@[expose] public section

namespace REUF2F.Jeffs2026Embedding
open Finset

/-- A Steiner triple system: triples such that each pair of distinct indices lies in exactly
one triple (Section 7). -/
structure SteinerTripleSystem (n : ℕ) where
  /-- The triples of the system. -/
  blocks : Finset (Finset (Fin n))
  triple_card : ∀ b ∈ blocks, #b = 3
  pair_unique : ∀ i j : Fin n, i ≠ j → ∃! b, b ∈ blocks ∧ i ∈ b ∧ j ∈ b

/-- The least dimension of a realization by bounded open convex sets, or `⊤` if none exists
(Section 1). -/
noncomputable def openEmbeddingDimension {n : ℕ} (C : Finset (Finset (Fin n))) : ℕ∞ :=
  sInf {m | ∃ d : ℕ, m = (d : ℕ∞) ∧
    ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i, IsOpen (U i) ∧ Convex ℝ (U i) ∧ Bornology.IsBounded (U i)) ∧
      ∀ σ : Finset (Fin n), σ ∈ C ↔
        ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ}

/-- **Conjecture 16** (arXiv v1, p. 14). Steiner triple codes have arbitrarily large open convex
embedding dimension. -/
@[category research open, AMS 52 92]
theorem conjecture_16 (d : ℕ) (hd : 1 ≤ d) :
    ∃ n > 0, ∃ S : SteinerTripleSystem n,
      (d : ℕ∞) ≤ openEmbeddingDimension
        (S.blocks ∪ Finset.univ.image (fun i : Fin n ↦ {i}) ∪ {∅}) := by
  sorry

end REUF2F.Jeffs2026Embedding
