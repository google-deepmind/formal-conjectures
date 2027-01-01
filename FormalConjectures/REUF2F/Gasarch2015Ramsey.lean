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
# Ramsey Game Numbers

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: William Gasarch, Clyde Kruskal, Dao Lu, Eric Weaver, and Natalie Wilkinson.
Origin: [University of Maryland REU-CAAR
2014](https://www.cs.umd.edu/projects/reucaar/highlights-2014.html).
Reference: W. Gasarch, C. Kruskal, D. Lu, E. Weaver, and N. Wilkinson, *Ramsey Game Numbers*,
undated research report (PDF version November 23, 2015).
-/

@[expose] public section

noncomputable section

namespace REUF2F.Gasarch2015Ramsey
open scoped Classical in
/-- Blue can force the first star on `n` vertices in the achievement game on `m` vertices
(Definitions 1.1-1.3). Here `true` means Blue moves next, and exhausted tied boards are not wins. -/
inductive BlueWins (n m : ℕ) :
    SimpleGraph (Fin m) → SimpleGraph (Fin m) → Bool → Prop
  | won {B R : SimpleGraph (Fin m)} {turn : Bool}
      (blue : ∃ v, n - 1 ≤ B.degree v) (red : ∀ v, R.degree v < n - 1) :
      BlueWins n m B R turn
  | blueMove {B R : SimpleGraph (Fin m)} {u v : Fin m}
      (blue : ∀ w, B.degree w < n - 1) (red : ∀ w, R.degree w < n - 1)
      (distinct : u ≠ v) (uncoloredBlue : ¬B.Adj u v) (uncoloredRed : ¬R.Adj u v)
      (next : BlueWins n m (B ⊔ SimpleGraph.edge u v) R false) :
      BlueWins n m B R true
  | redMove {B R : SimpleGraph (Fin m)}
      (blue : ∀ w, B.degree w < n - 1) (red : ∀ w, R.degree w < n - 1)
      (available : ∃ u v, u ≠ v ∧ ¬B.Adj u v ∧ ¬R.Adj u v)
      (next : ∀ u v, u ≠ v → ¬B.Adj u v → ¬R.Adj u v →
        BlueWins n m B (R ⊔ SimpleGraph.edge u v) true) :
      BlueWins n m B R false

/-- **Unnumbered conjecture** (Section 4(2)). For every star on at least six vertices, its Ramsey
game number is `2 * n - 4`.

Both first-player victory on that board and failure on every smaller complete board are
retained, with no Maker-Breaker or induced-star substitution. -/
@[category research open, AMS 5 91]
theorem star_ramsey_game_number (n : ℕ) (hn : 6 ≤ n) :
    BlueWins n (2 * n - 4) ⊥ ⊥ true ∧
      ∀ m : ℕ, m < 2 * n - 4 → ¬BlueWins n m ⊥ ⊥ true := by
  sorry

end REUF2F.Gasarch2015Ramsey
