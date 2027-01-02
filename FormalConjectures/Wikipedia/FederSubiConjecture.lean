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
# The Feder–Subi conjecture

*References:*
* [FS13] Feder, T. and Subi, C. (2013). "On hypercube labellings and antipodal monochromatic
  paths." *Discrete Appl. Math.* 161, pp. 1421--1426.
* [LL16] Leader, I. and Long, E. (2016). "Long geodesics in subgraphs of the cube."
  *Discrete Math.* 326, pp. 29--33.
* [Ki25] Kirchweger, M., Peitl, T., Subercaseaux, B. and Szeider, S. (2025).
  "From the Finite to the Infinite: Sharper Asymptotic Bounds on Norin's Conjecture via SAT."
  [arXiv:2511.08386](https://arxiv.org/abs/2511.08386).
* [Ho26] Hollom, L. (2026). "Hypercube geodesics with few colour changes."
  [arXiv:2605.20184](https://arxiv.org/abs/2605.20184).
-/

@[expose] public section

open SimpleGraph

namespace FederSubiConjecture

/-- The antipode of a vertex of the hypercube $Q_n$: flip every coordinate. -/
def antipode {n : ℕ} (v : Fin n → Bool) : Fin n → Bool := fun i => !v i

/-- The number of colour changes along a list of edges coloured by `c`. -/
def colourChanges {V : Type*} (c : Sym2 V → Bool) : List (Sym2 V) → ℕ
  | e :: f :: es => (if c e = c f then 0 else 1) + colourChanges c (f :: es)
  | _ => 0

/--
**The Feder–Subi conjecture** (Feder–Subi 2013, a form of a conjecture of Norine).

Every $2$-colouring of the edges of the $n$-dimensional hypercube $Q_n$ contains a path between
some vertex and its antipode that changes colour at most once.

The conjecture has been verified for $n \le 7$ by computer search; see [Ki25, Section 1.1]
and [Ho26, Section 1]. Hollom [Ho26] proved that
there is always a geodesic between some vertex and its antipode with $O(\sqrt n)$ colour
changes, but the conjecture itself remains open.
-/
@[category research open, AMS 5]
theorem feder_subi_conjecture (n : ℕ) (c : Sym2 (Fin n → Bool) → Bool) :
    ∃ (v : Fin n → Bool) (p : (hypercube n).Walk v (antipode v)),
      colourChanges c p.edges ≤ 1 := by
  sorry

/-- In $Q_1$, the single edge joins the two antipodal vertices, so it is a path with no colour
change. -/
@[category test, AMS 5]
theorem feder_subi_one (c : Sym2 (Fin 1 → Bool) → Bool) :
    ∃ (v : Fin 1 → Bool) (p : (hypercube 1).Walk v (antipode v)),
      colourChanges c p.edges ≤ 1 := by
  have hadj : (hypercube 1).Adj (fun _ => false) (fun _ => true) := by decide
  have hend : antipode (n := 1) (fun _ => false) = (fun _ => true) := by decide
  refine ⟨fun _ => false, Walk.cons hadj (Walk.nil.copy rfl hend.symm), ?_⟩
  simp [colourChanges]

/-- A monochromatic list of edges has no colour changes. -/
@[category test, AMS 5]
theorem colourChanges_const {V : Type*} (b : Bool) (l : List (Sym2 V)) :
    colourChanges (fun _ => b) l = 0 := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => rfl
    | cons f fs => simp [colourChanges, ih]

/-- A list of at most one edge has no colour changes. -/
@[category test, AMS 5]
theorem colourChanges_short {V : Type*} (c : Sym2 V → Bool) (l : List (Sym2 V))
    (hl : l.length ≤ 1) : colourChanges c l = 0 := by
  match l, hl with
  | [], _ => rfl
  | [_], _ => rfl

end FederSubiConjecture
