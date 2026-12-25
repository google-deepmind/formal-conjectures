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
# Erickson's conjecture on exactly coloured complete subgraphs

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/exact_colorings_of_graphs)
* [Er94] Erickson, M. (1994). "A conjecture concerning Ramsey's theorem."
  *Discrete Math.* 126, pp. 395--398.
* [SW99] Stacey, A. and Weidl, P. (1999). "The existence of exactly $m$-coloured complete
  subgraphs." *J. Combin. Theory Ser. B* 75, pp. 1--18.
* [Ra25] Ranđelović, Ž. (2025). "Exactly Colored Complete Subgraphs of Infinite Graphs."
  [arXiv:2512.04233](https://arxiv.org/abs/2512.04233).
-/

@[expose] public section

namespace ExactColoringsOfGraphs

/-- The set of colours used by the colouring `c` on the edges inside the set `S`. -/
def coloursUsed {c : ℕ} (col : Sym2 ℕ → Fin c) (S : Set ℕ) : Set (Fin c) :=
  {a | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ col s(x, y) = a}

/-- `S` is **exactly `m`-coloured** by `col` if exactly `m` colours appear on edges inside `S`. -/
def IsExactlyColoured {c : ℕ} (col : Sym2 ℕ → Fin c) (m : ℕ) (S : Set ℕ) : Prop :=
  (coloursUsed col S).ncard = m

/-- $P(c, m)$: every edge-colouring of the complete graph on $\mathbb{N}$ that uses exactly $c$
colours has a countably infinite complete subgraph that is exactly $m$-coloured. -/
def P (c m : ℕ) : Prop :=
  ∀ col : Sym2 ℕ → Fin c, (coloursUsed col Set.univ).ncard = c →
    ∃ S : Set ℕ, S.Infinite ∧ IsExactlyColoured col m S

/--
**Erickson's conjecture on exact colourings** (Erickson 1994).

For $c \ge m \ge 1$, every edge-colouring of a countably infinite complete graph that uses
exactly $c$ colours has a countably infinite complete subgraph using exactly $m$ colours if and
only if $m = 1$, $m = 2$, or $m = c$.

The statement holds for $m = 1$ by the infinite Ramsey theorem, for $m = 2$, and trivially for
$m = c$. Stacey and Weidl showed that for each $m \ge 3$ it fails for all large $c$, and
Ranđelović [Ra25] showed that for all large $m$ it fails for every $c > m$, leaving finitely many
pairs $(c, m)$.
-/
@[category research open, AMS 5]
theorem erickson_exact_coloring_conjecture :
    ∀ c m : ℕ, 1 ≤ m → m ≤ c → (P c m ↔ m = 1 ∨ m = 2 ∨ m = c) := by
  sorry

/-- $P(c, c)$ holds for every $c$: the whole vertex set is exactly $c$-coloured. -/
@[category test, AMS 5]
theorem P_self (c : ℕ) : P c c := by
  intro col hcol
  exact ⟨Set.univ, Set.infinite_univ, hcol⟩

/-- The colours used inside a set with at most one element form the empty set. -/
@[category test, AMS 5]
theorem coloursUsed_subsingleton {c : ℕ} (col : Sym2 ℕ → Fin c) (S : Set ℕ)
    (hS : S.Subsingleton) : coloursUsed col S = ∅ := by
  ext a
  simp only [coloursUsed, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, hx, y, hy, hxy, -⟩
  exact hxy (hS hx hy)

/-- A constant colouring uses exactly one colour on the whole vertex set. -/
@[category test, AMS 5]
theorem coloursUsed_const {c : ℕ} (a : Fin c) :
    (coloursUsed (fun _ => a) Set.univ).ncard = 1 := by
  have h : coloursUsed (fun _ => a) Set.univ = {a} := by
    ext b
    simp only [coloursUsed, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, -, -, -, -, hb⟩
      exact hb.symm
    · rintro rfl
      exact ⟨0, Set.mem_univ _, 1, Set.mem_univ _, by decide, rfl⟩
  rw [h, Set.ncard_singleton]

end ExactColoringsOfGraphs
