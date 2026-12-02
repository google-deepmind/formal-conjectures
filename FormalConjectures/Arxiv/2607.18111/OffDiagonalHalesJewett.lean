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
# Off-diagonal Hales–Jewett numbers

*References:*
- [arXiv:2607.18111](https://arxiv.org/abs/2607.18111) **On Hales-Jewett and Related Numbers** by
  *Nathan Conlon, Nayda Farnsworth and Aaron Robertson* (2026)

Conlon, Farnsworth, and Robertson introduce off-diagonal Hales–Jewett numbers $HJ(k, \ell; 2)$
for combinatorial lines (where colour $0$ avoids full $k$-lines and colour $1$ avoids contiguous
partial $\ell$-lines) together with their geometric-line counterparts $G(k, \ell; 2)$. They
conjecture $HJ(k, 2) = k$ for all $k$ (Conjecture A) and ask whether $HJ(k, 2) \le G(k, 2)$ for
all $k$ (Question D), noting $G(10, 2) = 7$.

Explicit SAT witnesses on the type simplex give $HJ(10, 2) \ge 8 > 7 = G(10, 2)$, resolving
Question D in the negative (see [`OffDiagonalHJ.lean`](https://github.com/ysmouhib/hj-vdw-reproducibility)).
-/

@[expose] public section

namespace Arxiv.«2607.18111»

/-- A combinatorial variable word over `[k]` of length `n`, represented as `w : Fin n → Option (Fin k)`
with at least one wildcard coordinate (`none`). -/
structure CombWord (n k : ℕ) where
  /-- Coordinate pattern: `none` is the wildcard `x`, `some c` is the fixed letter `c`. -/
  word : Fin n → Option (Fin k)
  /-- At least one coordinate is a wildcard. -/
  proper : ∃ i, word i = none

/-- Evaluate a combinatorial variable word at letter `a : Fin k`. -/
def CombWord.eval {n k : ℕ} (w : CombWord n k) (a : Fin k) : Fin n → Fin k :=
  fun i ↦ (w.word i).getD a

/-- `IsOffDiagHJ n k l` holds when every $2$-colouring of $[k]^n$ contains either a full
combinatorial $k$-line in colour `false` (red) or a contiguous partial $\ell$-line in colour `true`
(blue). Here `1 ≤ l ≤ k`. -/
def IsOffDiagHJ (n k l : ℕ) : Prop :=
  ∀ C : (Fin n → Fin k) → Bool,
    (∃ w : CombWord n k, ∀ a : Fin k, C (w.eval a) = false) ∨
    (∃ (w : CombWord n k) (j : ℕ) (_hj : j + l ≤ k),
      ∀ t : Fin l, C (w.eval ⟨j + t.1, by omega⟩) = true)

/-- The $2$-colour off-diagonal Hales–Jewett number $HJ(k, \ell; 2)$. -/
noncomputable def offDiagHJ (k l : ℕ) : ℕ :=
  sInf {n : ℕ | IsOffDiagHJ n k l}

/-- A geometric variable word over `[k]` of length `n` (`cg-word` containing at least one forward
wildcard `x` and at least one reflected wildcard `k - 1 - x`, Definition 19 of
[arXiv:2607.18111]). -/
structure GeomWord (n k : ℕ) where
  /-- Coordinate pattern: `Sum.inl c` is constant `c`, `Sum.inr false` is `x`, and
  `Sum.inr true` is `k - 1 - x`. -/
  word : Fin n → Fin k ⊕ Bool
  /-- At least one forward wildcard `x` appears. -/
  hasForward : ∃ i, word i = Sum.inr false
  /-- At least one reflected wildcard `k - 1 - x` appears. -/
  hasBackward : ∃ i, word i = Sum.inr true

/-- Evaluate a geometric variable word at letter `a : Fin k`. -/
def GeomWord.eval {n k : ℕ} (w : GeomWord n k) (a : Fin k) : Fin n → Fin k :=
  fun i ↦ match w.word i with
    | Sum.inl c => c
    | Sum.inr false => a
    | Sum.inr true => ⟨k - 1 - a.1, by omega⟩

/-- `IsGeometricOffDiagHJ n k l` holds when every $2$-colouring of $[k]^n$ contains either a full
geometric $k$-line in colour `false` or a contiguous partial geometric $\ell$-line in colour `true`.
-/
def IsGeometricOffDiagHJ (n k l : ℕ) : Prop :=
  ∀ C : (Fin n → Fin k) → Bool,
    (∃ w : GeomWord n k, ∀ a : Fin k, C (w.eval a) = false) ∨
    (∃ (w : GeomWord n k) (j : ℕ) (_hj : j + l ≤ k),
      ∀ t : Fin l, C (w.eval ⟨j + t.1, by omega⟩) = true)

/-- The $2$-colour off-diagonal geometric Hales–Jewett number $G(k, \ell; 2)$. -/
noncomputable def geometricOffDiagHJ (k l : ℕ) : ℕ :=
  sInf {n : ℕ | IsGeometricOffDiagHJ n k l}

/-- Sanity check: on `[k]^1`, there is no geometric word because a geometric line requires both a
forward wildcard `x` and a reflected wildcard `k - 1 - x`. -/
@[category test, AMS 5]
theorem not_isGeometricOffDiagHJ_one (k l : ℕ) : ¬ IsGeometricOffDiagHJ 1 k l := by
  intro h
  rcases h (fun _ ↦ false) with ⟨w, _⟩ | ⟨w, _, _, _⟩ <;>
  · obtain ⟨i, hi⟩ := w.hasForward
    obtain ⟨j, hj⟩ := w.hasBackward
    have hij : i = j := Subsingleton.elim i j
    rw [← hij, hi] at hj
    cases hj

/--
**Conjecture A** of Conlon, Farnsworth, and Robertson [arXiv:2607.18111]:
for all $k \ge 2$, the $2$-colour off-diagonal Hales–Jewett number satisfies $HJ(k, 2) = k$.
-/
@[category research open, AMS 5]
theorem conjecture_a : ∀ k ≥ 2, offDiagHJ k 2 = k := by
  sorry

/--
**Question D** of Conlon, Farnsworth, and Robertson [arXiv:2607.18111]:
"Does the following hold for all $k$: $HJ(k, 2) \le G(k, 2)$?"

The answer is negative: Conlon–Farnsworth–Robertson (Table 3) prove $G(10, 2) = 7$, while
a coordinate-symmetric $2$-colouring of $[10]^7$ avoids both red combinatorial $10$-lines and
blue contiguous $2$-lines, establishing $HJ(10, 2) \ge 8 > 7 = G(10, 2)$.
-/
@[category research solved, question, AMS 5]
theorem question_d : ¬ ∀ k ≥ 2, offDiagHJ k 2 ≤ geometricOffDiagHJ k 2 := by
  sorry

end Arxiv.«2607.18111»
