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
# OEIS A402915: Polyominoes with non-unique covariograms

Let $P \subset \mathbb{Z}^2$ be a finite set of cells (a polyomino). The covariogram $c_P(u)$ is defined 
as $c_P(u) = |P \cap (P + u)|$ for $u \in \mathbb{Z}^2$. Two polyominoes $P$ and $Q$ are 
congruent by translation or $180^\circ$ rotation if there exists $v \in \mathbb{Z}^2$ such that 
$Q = P + v$ or $Q = (-P) + v$. 

Let $a(n)$ be the number of free $n$-ominoes $P$ such that there exists an $n$-omino $Q$ 
with $c_P = c_Q$, where $Q$ is not a translate of $P$ and not a translate of the $180^\circ$ 
rotation of $P$. It is conjectured that $a(n) > 0$ if and only if $n = r \cdot s$ for 
some $r, s \geq 3$.

*References:*
- [OEIS A402915](https://oeis.org/A402915)
-/

@[expose] public section

namespace OeisA402915

/-- The covariogram of a finite set $P$ of cells of the square lattice:
$c_P(u) = |P \cap (P + u)|$. -/
def covariogram (P : Finset (ℤ × ℤ)) (u : ℤ × ℤ) : ℕ :=
  (P.filter (fun p => (p.1 + u.1, p.2 + u.2) ∈ P)).card

/-- Two cells are edge-adjacent. -/
def Adj (p q : ℤ × ℤ) : Prop :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1

/-- A polyomino is a nonempty finite set of cells that is edge-connected. -/
def IsPolyomino (P : Finset (ℤ × ℤ)) : Prop :=
  P.Nonempty ∧ ∀ p ∈ P, ∀ q ∈ P, Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ Adj x y) p q

/-- The rotation of a set of cells by $180^\circ$. -/
def rotate180 (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P.image (fun p => (-p.1, -p.2))

/-- Translation of a set of cells by $v$. -/
def translate (P : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  P.image (fun p => (p.1 + v.1, p.2 + v.2))

/--
Conjecture: there is an $n$-omino $P$ and an $n$-omino with the same covariogram that is neither a
translate of $P$ nor a translate of $P$ rotated by $180^\circ$, if and only if
$n = r s$ for some $r, s \geq 3$.
-/
@[category research open, AMS 5]
theorem oeis_a402915 (n : ℕ) :
    (∃ P Q : Finset (ℤ × ℤ), IsPolyomino P ∧ IsPolyomino Q ∧ P.card = n ∧ Q.card = n ∧
      covariogram P = covariogram Q ∧
      (∀ v : ℤ × ℤ, Q ≠ translate P v) ∧
      (∀ v : ℤ × ℤ, Q ≠ translate (rotate180 P) v))
    ↔ (∃ r s : ℕ, 3 ≤ r ∧ 3 ≤ s ∧ n = r * s) := by
  sorry

end OeisA402915
