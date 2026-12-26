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
# Monochromatic quantum graphs (inherited vertex colorings)

This file studies the existence of *monochromatic quantum graphs*: edge-coloured, edge-weighted
complete graphs whose perfect matchings induce vertex colourings, with the property that

- every **non-monochromatic** inherited vertex colouring has total weight `0`, while
- each of the `D` **monochromatic** colourings has total weight `1`.

In the quantum-optics motivation, such a construction corresponds to generating high-dimensional
multipartite GHZ-type states using probabilistic pair sources and linear optics (without additional
resources), where interference patterns can be expressed as weighted sums over perfect matchings.

## Main questions (informal)

- For `N = 4` and `D ≥ 4`, does there exist such a graph/weighting?
- For even `N ≥ 6` and `D ≥ 3`, does there exist such a graph/weighting?

## Formalisation sketch

A quantum graph with `N` vertices and `D` colours can be encoded by a weight function
`W : EdgeN N D α → α` (for a coefficient domain `α`).

For each assignment of vertex indices `ι : V N → Fin D`, we define a perfect-matching sum
`pmSumN N D W ι` (a sum over perfect matchings, where each matching contributes the product of the
corresponding edge weights determined by `ι`). The equation system `EqSystemN N D W` requires

`pmSumN N D W ι = 1` iff `ι` is constant (all entries equal), and `0` otherwise.

The open conjectures in this file ask for non-existence/existence of such `W` over various
coefficient domains (e.g. `ℂ`, `ℝ`, `ℤ`, and restricted integer weights).

## References

* [Krenn2017] M. Krenn, X. Gu, A. Zeilinger,
  "Quantum Experiments and Graphs: Multiparty States as Coherent Superpositions of Perfect Matchings",
  *Physical Review Letters* 119(24), 240403 (2017).

* [MO2018] [Vertex coloring inherited from perfect matchings (motivated by quantum physics)](https://mathoverflow.net/questions/311325),
  MathOverflow question 311325.

* [Gu2019] X. Gu, M. Erhard, A. Zeilinger, M. Krenn,
  "Quantum experiments and graphs II: Quantum interference, computation, and state generation",
  *PNAS* 116(10), 4147–4155 (2019).

* [Krenn2019] [Questions on the Structure of Perfect Matchings inspired by Quantum Physics](https://arxiv.org/abs/1902.06023)
  by *M. Krenn, X. Gu, U. Soltész*,
  Proc. 2nd Croatian Combinatorial Days, 57–70 (2019).

* [Chandran2022] [Edge-coloured graphs with only monochromatic perfect matchings and their connection to quantum physics](https://arxiv.org/abs/2202.05562)
  by *N. Chandran, S. Gajjala* (2022).

* [Chandran2024] [Krenn–Gu conjecture for sparse graphs](https://arxiv.org/abs/2407.00303)
  by *N. Chandran, S. Gajjala, S. Illickan, M. Krenn*, MFCS 2024.

* [Ki26] [A solver-free Lean 4 proof of the sharp bound $D \le N - 2$ for monochromatic quantum
  graph equation systems over integral domains](https://github.com/KitaKen1/monochromatic-quantum-graph-sharp-bound-lean/tree/6c5340384479dbb36129b2e0084449be2458cce2),
  commit `6c534038`.

* [Ki26b] [A solver-free Lean 4 proof that the monochromatic quantum graph equation system has no
  solution for $N = 10$ and $D = 8$ over integral domains](https://github.com/KitaKen1/monochromatic-quantum-graph-n10-d8-lean/tree/a9309005c7a27a2615f8e7eebef7a1db017809ab),
  commit `a9309005`.

* [Ra26] [A Lean 4 proof that the monochromatic quantum graph equation system has no solution over
  $\mathbb{C}$ for every even $N \geq 6$ and every $D \geq 3$](https://github.com/rrajasek95/krenn-conjecture/tree/56f495ae11cf4729e6173477cb25afff7342c8cf),
  commit `56f495ae`.
-/

@[expose] public section

open scoped Matrix
open scoped NNReal

namespace MonochromaticQuantumGraph

/-- Vertices of $K_N$. -/
abbrev V (N : Nat) := Fin N

/-- Edge label for $K_N$ with endpoint indices in `Fin D`.

We *intend* to build edges only with `u < v` (so undirected edges are represented once),
and our enumeration always pairs the first vertex in an ordered list with a later vertex.
-/
structure EdgeN (N D : Nat) where
  u : V N
  v : V N
  i : Fin D
  j : Fin D
deriving DecidableEq

/-- Weights on edges. -/
abbrev WeightsN (N D : Nat) (α : Type) := EdgeN N D → α

/-- Helper: build an `EdgeN` from endpoints and endpoint indices. -/
def mkEdge {N D : Nat} (u v : V N) (i j : Fin D) : EdgeN N D :=
  ⟨u, v, i, j⟩

/-- Ordered vertex list $[0, 1, \ldots, N-1]$. -/
def vertices : (N : Nat) → List (V N)
  | 0 => []
  | N + 1 =>
      (0 : Fin (N + 1)) :: (vertices N).map Fin.succ

/-
## `allEqual`: "all indices are equal"

We package the property "all indices `ι v` are equal" as a chain condition along a vertex list.

Concretely, `allEqualList ι L` means that the relation `ι v = ι w` holds between adjacent elements
of `L`. We implement this with `List.IsChain`, which is convenient for later reasoning and provides
good simp/decidability support.
-/

/-- Chain-equality along a list of vertices. -/
def allEqualList {N D : Nat} (ι : V N → Fin D) (L : List (V N)) : Prop :=
  List.IsChain (fun v w => ι v = ι w) L

/-- All indices equal on `Fin N` (using the canonical ordered vertex list). -/
def allEqual {N D : Nat} (ι : V N → Fin D) : Prop :=
  allEqualList ι (vertices N)

/-- Instance: `allEqualList ι L` is decidable. -/
instance {N D : Nat} (ι : V N → Fin D) (L : List (V N)) :
    Decidable (allEqualList ι L) := by
  letI : DecidableRel (fun v w : V N => ι v = ι w) := fun v w => inferInstance
  unfold allEqualList
  infer_instance

/-- Instance: `allEqual ι` is decidable. -/
instance {N D : Nat} (ι : V N → Fin D) : Decidable (allEqual ι) := by
  unfold allEqual
  infer_instance

/-
## Perfect matching sum, general `N`

Fix a semiring `α`, a weight function `W : WeightsN N D α`, and an index assignment
`ι : V N → Fin D`. The next definitions compute the sum over perfect matchings of the complete graph
on `N` vertices, where each edge is selected with the endpoint indices given by `ι`.

We define an auxiliary function `pmSumListAux W ι n L` with a decreasing fuel parameter `n`
(used only for termination). In the intended use, we call it with `n = L.length`.

Intuition (when `n = L.length`):

* `n = 0` : the empty matching contributes `1` (empty product).
* `n = 1` : odd number of vertices, so no perfect matchings; value `0`.
* `n = n' + 2` and `L = v :: vs`:
  pair `v` with each `u ∈ vs`, multiply the edge weight by the recursive contribution on the
  remaining vertices `vs.erase u`, and sum over `u`.
-/

/-- Auxiliary perfect-matching sum on a vertex list, using a fuel parameter `n` for termination.

When called as `pmSumListAux W ι L.length L`, this computes the weighted sum over all perfect
matchings on the vertices in `L`. The recursion pairs the head vertex with each later vertex and
recurses on the remaining vertices.

For lists of odd length, there are no perfect matchings and the value is `0`. -/
def pmSumListAux {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D) :
    Nat → List (V N) → α
  | 0, _ => 1
  | 1, _ => 0
  | _ + 2, [] => 1
  | _ + 2, [_] => 0
  | n + 2, v :: vs =>
      (vs.map (fun u =>
          W (mkEdge v u (ι v) (ι u)) *
            pmSumListAux W ι n (vs.erase u)
        )).sum

/-- Perfect-matching sum on a list: run `pmSumListAux` with `fuel = L.length`. -/
def pmSumList {α : Type} [Semiring α] {N D : Nat}
    (W : WeightsN N D α) (ι : V N → Fin D) (L : List (V N)) : α :=
  pmSumListAux W ι L.length L

/-- The perfect-matching sum for $K_N$: use the canonical ordered vertex list `vertices N`. -/
def pmSumN {α : Type} [Semiring α] (N D : Nat)
    (W : WeightsN N D α) (ι : V N → Fin D) : α :=
  pmSumList W ι (vertices N)

/-- The monochromatic quantum graph equation system for $K_N$.

For every index assignment $\iota : V_N \to \mathrm{Fin}\, D$, the perfect-matching sum equals $1$
if $\iota$ is constant (monochromatic inherited vertex colouring), and equals $0$ otherwise. -/
def EqSystemN {α : Type} [Semiring α] (N D : Nat) (W : WeightsN N D α) : Prop :=
  ∀ ι : V N → Fin D,
    pmSumN N D W ι =
      (if allEqual ι then (1 : α) else (0 : α))

/-- Restricting the colours along `g` and applying a ring homomorphism `f` to the weights commutes
with the perfect-matching sum. -/
@[category API, AMS 5 14 81]
theorem pmSumListAux_map {α β : Type} [Semiring α] [Semiring β] (f : α →+* β) {N D D' : Nat}
    (g : Fin D → Fin D') (W : WeightsN N D' α) (ι : V N → Fin D) (n : Nat) (L : List (V N)) :
    pmSumListAux (fun e => f (W ⟨e.u, e.v, g e.i, g e.j⟩)) ι n L =
      f (pmSumListAux W (g ∘ ι) n L) := by
  induction n using Nat.twoStepInduction generalizing L with
  | zero => simp [pmSumListAux]
  | one => simp [pmSumListAux]
  | more n ih _ =>
    rcases L with _ | ⟨v, _ | ⟨u, vs⟩⟩
    · simp [pmSumListAux]
    · simp [pmSumListAux]
    · simp only [pmSumListAux, ih, map_list_sum, List.map_map, mkEdge, Function.comp_def, map_mul]

/-- A solution of the equation system stays a solution after restricting the colours along an
injective map and applying a ring homomorphism to the weights. -/
@[category API, AMS 5 14 81]
theorem EqSystemN.map {α β : Type} [Semiring α] [Semiring β] (f : α →+* β) {N D D' : Nat}
    {g : Fin D → Fin D'} (hg : g.Injective) {W : WeightsN N D' α} (hW : EqSystemN N D' W) :
    EqSystemN N D (fun e => f (W ⟨e.u, e.v, g e.i, g e.j⟩)) := by
  intro ι
  have h : allEqual (g ∘ ι) ↔ allEqual ι := by simp [allEqual, allEqualList, hg.eq_iff]
  rw [pmSumN, pmSumList, pmSumListAux_map, ← pmSumList, ← pmSumN, hW (g ∘ ι)]
  by_cases hι : allEqual ι <;> simp [hι, h]

/-
# Witnesses & theorems (sanity checks)

These proofs use `native_decide` over `ℕ` to verify the equation system computationally.
For witnesses that use only `0` and `1`, the result transfers to any semiring `α` since the
computation tree is identical. For the `ℂ` case, the proof uses `fin_cases` + `norm_num`.
-/

/-- Instance: `EqSystemN N D W` is decidable when `α` has decidable equality. -/
instance instDecidableEqSystemN {N D : Nat} {α : Type} [Semiring α] [DecidableEq α]
    (W : WeightsN N D α) : Decidable (EqSystemN N D W) :=
  Fintype.decidableForallFintype

/- ## N = 4, D = 2 (works over any semiring α): witness & proof -/
section N4_D2
variable {α : Type} [Semiring α]

def Witness4_d2 : WeightsN 4 2 α :=
  fun e =>
    if e = mkEdge 0 1 0 0 then (1 : α) else
    if e = mkEdge 2 3 0 0 then (1 : α) else
    if e = mkEdge 0 2 1 1 then (1 : α) else
    if e = mkEdge 1 3 1 1 then (1 : α) else
    (0 : α)

/-- Sanity check over `ℕ` using `native_decide`. -/
@[category test, AMS 5 14 81]
private theorem eqSystem4_d2_nat :
    EqSystemN 4 2 (Witness4_d2 (α := ℕ)) := by
  native_decide

@[category test, AMS 5 14 81]
theorem eqSystem4_has_solution_d2 :
    ∃ W : WeightsN 4 2 α, EqSystemN 4 2 W := by
  refine ⟨Witness4_d2 (α := α), ?_⟩
  intro ι
  have h :
      ∀ a b c d : Fin 2,
        pmSumN 4 2 (W := Witness4_d2 (α := α)) ![a, b, c, d] =
          (if allEqual ![a, b, c, d] then (1 : α) else (0 : α)) := by
    intro a b c d
    simp [pmSumN, pmSumList, pmSumListAux, vertices,
      allEqual, allEqualList, Witness4_d2, mkEdge]
    fin_cases a <;> simp <;> fin_cases b <;> simp <;> fin_cases c <;> simp <;> fin_cases d <;>
      simp
  have hι : ι = ![ι 0, ι 1, ι 2, ι 3] := by funext k; fin_cases k <;> simp
  rw [hι]; exact h (ι 0) (ι 1) (ι 2) (ι 3)

end N4_D2

/- ## N = 4, D = 3 (works over any semiring α): witness & proof -/
section N4_D3
variable {α : Type} [Semiring α]

def Witness4_d3 : WeightsN 4 3 α :=
  fun e =>
    if e = mkEdge 0 1 0 0 then (1 : α) else
    if e = mkEdge 2 3 0 0 then (1 : α) else
    if e = mkEdge 0 2 1 1 then (1 : α) else
    if e = mkEdge 1 3 1 1 then (1 : α) else
    if e = mkEdge 0 3 2 2 then (1 : α) else
    if e = mkEdge 1 2 2 2 then (1 : α) else
    (0 : α)

/-- Sanity check over `ℕ` using `native_decide`. -/
@[category test, AMS 5 14 81]
private theorem eqSystem4_d3_nat :
    EqSystemN 4 3 (Witness4_d3 (α := ℕ)) := by
  native_decide

@[category test, AMS 5 14 81]
theorem eqSystem4_has_solution_d3 :
    ∃ W : WeightsN 4 3 α, EqSystemN 4 3 W := by
  refine ⟨Witness4_d3 (α := α), ?_⟩
  intro ι
  have h :
      ∀ a b c d : Fin 3,
        pmSumN 4 3 (W := Witness4_d3 (α := α)) ![a, b, c, d] =
          (if allEqual ![a, b, c, d] then (1 : α) else (0 : α)) := by
    intro a b c d
    simp [pmSumN, pmSumList, pmSumListAux, vertices,
        allEqual, allEqualList, Witness4_d3, mkEdge]
    fin_cases a <;> simp <;> fin_cases b <;> simp <;> fin_cases c <;> simp <;> fin_cases d <;>
      simp
  have hι : ι = ![ι 0, ι 1, ι 2, ι 3] := by funext k; fin_cases k <;> simp
  rw [hι]; exact h (ι 0) (ι 1) (ι 2) (ι 3)

end N4_D3

/- ## N = 6, D = 2 (works over any semiring α): witness & proof -/
section N6_D2
variable {α : Type} [Semiring α]

def Witness6_d2 : WeightsN 6 2 α :=
  fun e =>
    if e = mkEdge 0 1 0 0 then (1 : α) else
    if e = mkEdge 2 3 0 0 then (1 : α) else
    if e = mkEdge 4 5 0 0 then (1 : α) else
    if e = mkEdge 0 5 1 1 then (1 : α) else
    if e = mkEdge 1 2 1 1 then (1 : α) else
    if e = mkEdge 3 4 1 1 then (1 : α) else
    (0 : α)

/-- Sanity check over `ℕ` using `native_decide`. -/
@[category test, AMS 5 14 81]
private theorem eqSystem6_d2_nat :
    EqSystemN 6 2 (Witness6_d2 (α := ℕ)) := by
  native_decide

@[category test, AMS 5 14 81]
theorem eqSystem6_has_solution_d2 :
    ∃ W : WeightsN 6 2 α, EqSystemN 6 2 W := by
  refine ⟨Witness6_d2 (α := α), ?_⟩
  intro ι
  have h :
      ∀ a b c d e f : Fin 2,
        pmSumN 6 2 (W := Witness6_d2 (α := α)) ![a, b, c, d, e, f] =
          (if allEqual ![a, b, c, d, e, f] then (1 : α) else (0 : α)) := by
    intro a b c d e f
    simp [pmSumN, pmSumList, pmSumListAux, vertices,
      allEqual, allEqualList, Witness6_d2, mkEdge]
    fin_cases a <;> simp <;> fin_cases b <;> simp <;> fin_cases c <;> simp <;>
    fin_cases d <;> simp <;> fin_cases e <;> simp <;> fin_cases f <;> simp
  have hι : ι = ![ι 0, ι 1, ι 2, ι 3, ι 4, ι 5] := by funext k; fin_cases k <;> simp
  rw [hι]; exact h (ι 0) (ι 1) (ι 2) (ι 3) (ι 4) (ι 5)

end N6_D2

/-
# Known obstruction for nonnegative real weights (Bogdanov)

Informal proof ("Bogdanov's lemma"): see
[MathOverflow answer](https://mathoverflow.net/questions/267002/graphs-with-only-disjoint-perfect-matchings/267013#267013).

We record it as `research solved` statements over `ℝ≥0`, without formalizing the proof here.
-/

/-- Bogdanov: for $N = 4$ and all $D \geq 4$, no solution exists over $\mathbb{R}_{\geq 0}$. -/
@[category research solved, AMS 5 14 81]
theorem eqSystem4_no_solution_nnreal_ge4 :
    ∀ D : Nat, D ≥ 4 →
      ¬ ∃ W : WeightsN 4 D ℝ≥0, EqSystemN 4 D W := by
  rintro D hD ⟨W, hW⟩
  have hpm4 (ι : V 4 → Fin D) :
      pmSumN 4 D W ι =
        W (mkEdge 0 1 (ι 0) (ι 1)) * W (mkEdge 2 3 (ι 2) (ι 3)) +
        W (mkEdge 0 2 (ι 0) (ι 2)) * W (mkEdge 1 3 (ι 1) (ι 3)) +
        W (mkEdge 0 3 (ι 0) (ι 3)) * W (mkEdge 1 2 (ι 1) (ι 2)) := by
    simp [pmSumN, pmSumList, pmSumListAux, vertices, add_assoc]
  have hM : ∀ c : Fin D, ∃ k : Fin 3,
      match k with
      | 0 => W (mkEdge 0 1 c c) * W (mkEdge 2 3 c c) ≠ 0
      | 1 => W (mkEdge 0 2 c c) * W (mkEdge 1 3 c c) ≠ 0
      | 2 => W (mkEdge 0 3 c c) * W (mkEdge 1 2 c c) ≠ 0 := by
    intro c
    have hc := hW (fun _ => c)
    rw [hpm4] at hc
    simp only [allEqual, allEqualList, vertices, List.map, List.isChain_cons_cons,
      List.isChain_singleton, and_self, ↓reduceIte] at hc
    by_contra h; push Not at h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    dsimp only at h0 h1 h2
    push Not at h0 h1 h2
    rw [h0, h1, h2, add_zero, add_zero] at hc
    exact zero_ne_one hc
  choose f hf using hM
  obtain ⟨c1, c2, hne, hfeq⟩ : ∃ c1 c2 : Fin D, c1 ≠ c2 ∧ f c1 = f c2 :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
  have hkill (ι : V 4 → Fin D) (hι : ¬ allEqual ι) :
      W (mkEdge 0 1 (ι 0) (ι 1)) * W (mkEdge 2 3 (ι 2) (ι 3)) = 0 ∧
      W (mkEdge 0 2 (ι 0) (ι 2)) * W (mkEdge 1 3 (ι 1) (ι 3)) = 0 ∧
      W (mkEdge 0 3 (ι 0) (ι 3)) * W (mkEdge 1 2 (ι 1) (ι 2)) = 0 := by
    have hz := hW ι
    rw [hpm4, ite_eq_right hι] at hz
    simp only [add_eq_zero] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  have h1 := hf c1; have h2 := hf c2; rw [← hfeq] at h2
  rcases hk : f c1 with ⟨k, hklt⟩
  rw [hk] at h1 h2
  interval_cases k
  · exact absurd ((hkill ![c1, c1, c2, c2] (by simp [allEqual, allEqualList, vertices, hne])).1)
      (mul_ne_zero (left_ne_zero_of_mul h1) (right_ne_zero_of_mul h2))
  · exact absurd ((hkill ![c1, c2, c1, c2] (by simp [allEqual, allEqualList, vertices, hne])).2.1)
      (mul_ne_zero (left_ne_zero_of_mul h1) (right_ne_zero_of_mul h2))
  · exact absurd ((hkill ![c1, c2, c2, c1] (by simp [allEqual, allEqualList, vertices, hne])).2.2)
      (mul_ne_zero (left_ne_zero_of_mul h1) (right_ne_zero_of_mul h2))

set_option linter.style.formal_proof_palomar false in
/-- Bogdanov: for all even $N \geq 6$ and $D \geq 3$, no solution exists over $\mathbb{R}_{\geq 0}$. -/
@[category research solved, AMS 5 14 81,
  formal_proof using lean4 at "https://github.com/synsis/CanonLeanBridge/blob/8545b52f4d80c1007ca362d10ca7e190c165a906/proofs/MonochromaticQuantumGraph_NNReal_EvenGe6Ge3/Bridge_MonochromaticQuantumGraph_NNReal_EvenGe6Ge3.lean"]
theorem eqSystem_no_solution_nnreal_even_ge6_ge3 :
    ∀ N D : Nat,
      N ≥ 6 → Even N → D ≥ 3 →
        ¬ ∃ W : WeightsN N D ℝ≥0, EqSystemN N D W := by
  sorry

/-
# Conjectures

We state the same family of "no-solution" conjectures for multiple coefficient domains:

* `ℂ` (complex)
* `ℝ` (real)
* `ℤ` (integers)
* `{-1,0,1} ⊆ ℤ` (integer weights restricted pointwise to -1/0/1)

All "general" conjectures are restricted to even `N`.
-/

/- ## Conjectures over ℂ -/


set_option linter.style.formal_proof_palomar false in
/-- For all even $N \geq 4$ and $D = N$, does there exist no solution to the monochromatic quantum
graph equation system over $\mathbb{C}$?

The DeepMind prover agent has found a formal proof for this statement.
-/
@[category research solved, question, AMS 5 14 81, formal_proof using formal_conjectures at
"https://github.com/google-deepmind/formal-conjectures/blob/af88acbf9da0f26e3e934743a819e986e02f6875/FormalConjectures/Paper/MonochromaticQuantumGraph.lean#L1006"]
theorem eqSystem_no_solution_even_ge4_d_eq_n_explicit :
    ∀ N : Nat, N ≥ 4 → Even N →
      ¬ ∃ W : WeightsN N N ℂ, EqSystemN N N W := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- For $N = 4$ and $D = 4$, does there exist no solution to the monochromatic quantum
graph equation system over $\mathbb{C}$?

This is the $D = N$ case, proved using `eqSystem_no_solution_even_ge4_d_eq_n_explicit`. -/
@[category research solved, question, AMS 5 14 81, formal_proof using formal_conjectures at
"https://github.com/google-deepmind/formal-conjectures/blob/af88acbf9da0f26e3e934743a819e986e02f6875/FormalConjectures/Paper/MonochromaticQuantumGraph.lean#L1021"]
theorem eqSystem4_no_solution_d4 :
    ¬ ∃ W : WeightsN 4 4 ℂ, EqSystemN 4 4 W := by
  sorry


set_option linter.style.formal_proof_palomar false in
/-- For $N = 4$ and all $D \geq 4$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

The DeepMind prover agent has found a formal proof of this statement.
-/
@[category research solved, question, AMS 5 14 81, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/4854c7233c58a7dce45fdd58b1826abf2c9c1a0f/FormalConjectures/Paper/MonochromaticQuantumGraph.lean#L549"]
theorem eqSystem4_no_solution_ge4 :
    ∀ D : Nat, D ≥ 4 →
      ¬ ∃ W : WeightsN 4 D ℂ, EqSystemN 4 D W := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- For $N = 6$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

A complete Lean 4 proof is available in the linked external certificate repository.
-/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/algal/krenn-gu-6x3-certificate/blob/c04696e515e0c02be140353fb52ea60c62e827b1/KrennGuCertificate/Unrestricted.lean#L201-L222"]
theorem eqSystem6_no_solution_d3 :
    ¬ ∃ W : WeightsN 6 3 ℂ, EqSystemN 6 3 W := by
  sorry


set_option linter.style.formal_proof_palomar false in
/-- For $N = 6$ and $D = 4$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$? -/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/monochromatic-quantum-graph-n6-d4-lean/blob/7d30141a19714986d6f9e632314fd880c9a1e86e/lean/QuantumCR/FormalConjecturesWrapper.lean#L30-L37"]
theorem eqSystem6_no_solution_d4 :
    ¬ ∃ W : WeightsN 6 4 ℂ, EqSystemN 6 4 W := by
  sorry


set_option linter.style.formal_proof_palomar false in
/-- For $N = 6$ and $D = 5$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

The sharp bound $D \le N - 2$ over an integral domain [Ki26] settles this: here $D = N - 1$. -/
@[category research solved, question, AMS 5 14 81, formal_proof using lean4 at
"https://github.com/KitaKen1/monochromatic-quantum-graph-sharp-bound-lean/blob/6c5340384479dbb36129b2e0084449be2458cce2/lean/QuantumCR/FormalConjecturesWrappers.lean#L55-L62"]
theorem eqSystem6_no_solution_d5 :
    ¬ ∃ W : WeightsN 6 5 ℂ, EqSystemN 6 5 W := by
  sorry


set_option linter.style.formal_proof_palomar false in
/-- For $N = 6$ and $D = 6$, does there exist no solution to the monochromatic quantum
graph equation system over $\mathbb{C}$?

This follows from `eqSystem_no_solution_even_ge4_d_eq_n_explicit`. -/
@[category research solved, question, AMS 5 14 81, formal_proof using formal_conjectures at
"https://github.com/google-deepmind/formal-conjectures/blob/af88acbf9da0f26e3e934743a819e986e02f6875/FormalConjectures/Paper/MonochromaticQuantumGraph.lean#L1074"]
theorem eqSystem6_no_solution_d6 :
    ¬ ∃ W : WeightsN 6 6 ℂ, EqSystemN 6 6 W := by
  sorry

/-- For $N = 6$ and all $D \geq 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

This follows from `eqSystem6_no_solution_d3`: a solution with $D \geq 3$ colours restricts to a
solution with $3$ colours. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem6_no_solution_ge3 :
    ∀ D : Nat, D ≥ 3 →
      ¬ ∃ W : WeightsN 6 D ℂ, EqSystemN 6 D W := by
  rintro D hD ⟨W, hW⟩
  exact eqSystem6_no_solution_d3 ⟨_, hW.map (.id ℂ) (Fin.castLE_injective hD)⟩

/-- For all even $N \geq 6$ and $D \geq 3$, does there exist no solution to the monochromatic
quantum graph equation system over $\mathbb{C}$?

This is the Krenn–Gu conjecture for arbitrary complex weights. A formal proof is given in [Ra26]. -/
@[category research solved, question, AMS 5 14 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000065"]
theorem eqSystem_no_solution_ge6_ge3 :
    ∀ N D : Nat, N ≥ 6 → Even N → D ≥ 3 →
      ¬ ∃ W : WeightsN N D ℂ, EqSystemN N D W := by
  sorry

/-- For $N = 8$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

This is a special case of `eqSystem_no_solution_ge6_ge3`. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem8_no_solution_d3 :
    ¬ ∃ W : WeightsN 8 3 ℂ, EqSystemN 8 3 W :=
  eqSystem_no_solution_ge6_ge3 8 3 (by norm_num) (by decide) (by norm_num)

set_option linter.style.formal_proof_palomar false in
/-- For $N = 8$ and $D = 10$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

The DeepMind prover agent has found a formal proof of this statement.
-/
@[category research solved, question, AMS 5 14 81, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/2cc6df2e95835d759caedb15e36b70025b2eae2c/FormalConjectures/Paper/MonochromaticQuantumGraph.lean#L853"]
theorem eqSystem8_no_solution_d10 :
    ¬ ∃ W : WeightsN 8 10 ℂ, EqSystemN 8 10 W := by
  sorry

/-- For $N = 10$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

This is a special case of `eqSystem_no_solution_ge6_ge3`. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem10_no_solution_d3 :
    ¬ ∃ W : WeightsN 10 3 ℂ, EqSystemN 10 3 W :=
  eqSystem_no_solution_ge6_ge3 10 3 (by norm_num) (by decide) (by norm_num)

/-- For $N = 10$ and $D = 4$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

This is a special case of `eqSystem_no_solution_ge6_ge3`. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem10_no_solution_d4 :
    ¬ ∃ W : WeightsN 10 4 ℂ, EqSystemN 10 4 W :=
  eqSystem_no_solution_ge6_ge3 10 4 (by norm_num) (by decide) (by norm_num)

/-- For $N = 10$ and $D = 5$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

This is a special case of `eqSystem_no_solution_ge6_ge3`. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem10_no_solution_d5 :
    ¬ ∃ W : WeightsN 10 5 ℂ, EqSystemN 10 5 W :=
  eqSystem_no_solution_ge6_ge3 10 5 (by norm_num) (by decide) (by norm_num)

/-- For $N = 10$ and $D = 6$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

This is a special case of `eqSystem_no_solution_ge6_ge3`. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem10_no_solution_d6 :
    ¬ ∃ W : WeightsN 10 6 ℂ, EqSystemN 10 6 W :=
  eqSystem_no_solution_ge6_ge3 10 6 (by norm_num) (by decide) (by norm_num)

/-- For $N = 10$ and $D = 7$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

This is a special case of `eqSystem_no_solution_ge6_ge3`. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem10_no_solution_d7 :
    ¬ ∃ W : WeightsN 10 7 ℂ, EqSystemN 10 7 W :=
  eqSystem_no_solution_ge6_ge3 10 7 (by norm_num) (by decide) (by norm_num)

set_option linter.style.formal_proof_palomar false in
/-- For $N = 10$ and $D = 8$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

The sharp bound $D \le N - 2$ of [Ki26] does not cover this equality case $D = N - 2$; it is
settled over an integral domain in [Ki26b]. -/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/monochromatic-quantum-graph-n10-d8-lean/blob/a9309005c7a27a2615f8e7eebef7a1db017809ab/lean/QuantumGraphTenEightFC.lean#L5466-L5473"]
theorem eqSystem10_no_solution_d8 :
    ¬ ∃ W : WeightsN 10 8 ℂ, EqSystemN 10 8 W := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- For $N = 10$ and $D = 9$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

The sharp bound $D \le N - 2$ over an integral domain [Ki26] settles this: here $D = N - 1$. -/
@[category research solved, question, AMS 5 14 81, formal_proof using lean4 at
"https://github.com/KitaKen1/monochromatic-quantum-graph-sharp-bound-lean/blob/6c5340384479dbb36129b2e0084449be2458cce2/lean/QuantumCR/FormalConjecturesWrappers.lean#L73-L80"]
theorem eqSystem10_no_solution_d9 :
    ¬ ∃ W : WeightsN 10 9 ℂ, EqSystemN 10 9 W := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- For $N = 10$ and $D = 10$, does there exist no solution to the monochromatic quantum
graph equation system over $\mathbb{C}$?

This follows from the $D = N$ case, see `eqSystem_no_solution_even_ge4_d_eq_n_explicit`. -/
@[category research solved, question, AMS 5 14 81, formal_proof using formal_conjectures at
"https://github.com/google-deepmind/formal-conjectures/blob/af88acbf9da0f26e3e934743a819e986e02f6875/FormalConjectures/Paper/MonochromaticQuantumGraph.lean#L1167"]
theorem eqSystem10_no_solution_d10 :
    ¬ ∃ W : WeightsN 10 10 ℂ, EqSystemN 10 10 W := by
  sorry

/-- For $N = 12$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

This is a special case of `eqSystem_no_solution_ge6_ge3`. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem12_no_solution_d3 :
    ¬ ∃ W : WeightsN 12 3 ℂ, EqSystemN 12 3 W :=
  eqSystem_no_solution_ge6_ge3 12 3 (by norm_num) (by decide) (by norm_num)

/-- For $N = 14$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

This is a special case of `eqSystem_no_solution_ge6_ge3`. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem14_no_solution_d3 :
    ¬ ∃ W : WeightsN 14 3 ℂ, EqSystemN 14 3 W :=
  eqSystem_no_solution_ge6_ge3 14 3 (by norm_num) (by decide) (by norm_num)

/-- For $N = 16$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{C}$?

This is a special case of `eqSystem_no_solution_ge6_ge3`. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem16_no_solution_d3 :
    ¬ ∃ W : WeightsN 16 3 ℂ, EqSystemN 16 3 W :=
  eqSystem_no_solution_ge6_ge3 16 3 (by norm_num) (by decide) (by norm_num)



/- ## Open conjectures over ℝ -/


set_option linter.style.formal_proof_palomar false in
/-- For $N = 4$ and all $D \geq 4$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{R}$?

This follows from the solution of the complex version of the problem
(see `eqSystem4_no_solution_ge4`)
-/
@[category research solved, question, AMS 5 14 81, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/4854c7233c58a7dce45fdd58b1826abf2c9c1a0f/FormalConjectures/Paper/MonochromaticQuantumGraph.lean#L738"]
theorem eqSystem4_no_solution_ge4_real :
    ∀ D : Nat, D ≥ 4 →
      ¬ ∃ W : WeightsN 4 D ℝ, EqSystemN 4 D W := by
  sorry

/-- For $N = 6$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{R}$?

This follows from `eqSystem6_no_solution_d3`: a real solution is a complex solution. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem6_no_solution_d3_real :
    ¬ ∃ W : WeightsN 6 3 ℝ, EqSystemN 6 3 W := by
  rintro ⟨W, hW⟩
  exact eqSystem6_no_solution_d3 ⟨_, hW.map Complex.ofRealHom Function.injective_id⟩

set_option linter.style.formal_proof_palomar false in
/-- For $N = 6$ and $D = 5$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{R}$?

The sharp bound $D \le N - 2$ over an integral domain [Ki26] settles this: here $D = N - 1$. -/
@[category research solved, question, AMS 5 14 81, formal_proof using lean4 at
"https://github.com/KitaKen1/monochromatic-quantum-graph-sharp-bound-lean/blob/6c5340384479dbb36129b2e0084449be2458cce2/lean/QuantumCR/FormalConjecturesWrappers.lean#L64-L71"]
theorem eqSystem6_no_solution_d5_real :
    ¬ ∃ W : WeightsN 6 5 ℝ, EqSystemN 6 5 W := by
  sorry

/-- For $N = 6$ and all $D \geq 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{R}$?

This follows from `eqSystem6_no_solution_ge3`: a real solution is a complex solution. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem6_no_solution_ge3_real :
    ∀ D : Nat, D ≥ 3 →
      ¬ ∃ W : WeightsN 6 D ℝ, EqSystemN 6 D W := by
  rintro D hD ⟨W, hW⟩
  exact eqSystem6_no_solution_ge3 D hD ⟨_, hW.map Complex.ofRealHom Function.injective_id⟩

/-- For $N = 8$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{R}$?

This follows from `eqSystem8_no_solution_d3`: a real solution is a complex solution. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem8_no_solution_d3_real :
    ¬ ∃ W : WeightsN 8 3 ℝ, EqSystemN 8 3 W := by
  rintro ⟨W, hW⟩
  exact eqSystem8_no_solution_d3 ⟨_, hW.map Complex.ofRealHom Function.injective_id⟩



/-- For $N = 10$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{R}$?

This follows from `eqSystem10_no_solution_d3`: a real solution is a complex solution. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem10_no_solution_d3_real :
    ¬ ∃ W : WeightsN 10 3 ℝ, EqSystemN 10 3 W := by
  rintro ⟨W, hW⟩
  exact eqSystem10_no_solution_d3 ⟨_, hW.map Complex.ofRealHom Function.injective_id⟩

/-- For all even $N \geq 6$ and $D \geq 3$, does there exist no solution to the monochromatic
quantum graph equation system over $\mathbb{R}$?

This follows from `eqSystem_no_solution_ge6_ge3`: a real solution is a complex solution. -/
@[category research solved, question, AMS 5 14 81]
theorem eqSystem_no_solution_ge6_ge3_real :
    ∀ N D : Nat, N ≥ 6 → Even N → D ≥ 3 →
      ¬ ∃ W : WeightsN N D ℝ, EqSystemN N D W := by
  rintro N D hN heven hD ⟨W, hW⟩
  exact eqSystem_no_solution_ge6_ge3 N D hN heven hD
    ⟨_, hW.map Complex.ofRealHom Function.injective_id⟩

/- ## Open conjectures over ℤ -/

set_option linter.style.formal_proof_palomar false in
/-- For $N = 4$ and all $D \geq 4$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{Z}$?

This follows from the solution of the complex version of the problem
(see `eqSystem4_no_solution_ge4`).
-/
@[category research solved, question, AMS 5 14 81, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/4854c7233c58a7dce45fdd58b1826abf2c9c1a0f/FormalConjectures/Paper/MonochromaticQuantumGraph.lean#L836"]
theorem eqSystem4_no_solution_ge4_int :
    ∀ D : Nat, D ≥ 4 →
      ¬ ∃ W : WeightsN 4 D ℤ, EqSystemN 4 D W := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- For $N = 6$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{Z}$? -/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/monochromatic-quantum-graphs-lean/blob/d3ed1892ef181f5f5f5d61d9b5817f05b53a6675/lean/QuantumLean/FormalConjecturesWrappers.lean#L32-L39"]
theorem eqSystem6_no_solution_d3_int :
    ¬ ∃ W : WeightsN 6 3 ℤ, EqSystemN 6 3 W := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- For $N = 6$ and $D = 5$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{Z}$? -/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/monochromatic-quantum-graphs-lean/blob/d3ed1892ef181f5f5f5d61d9b5817f05b53a6675/lean/QuantumLean/FormalConjecturesWrappers.lean#L41-L48"]
theorem eqSystem6_no_solution_d5_int :
    ¬ ∃ W : WeightsN 6 5 ℤ, EqSystemN 6 5 W := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- For $N = 6$ and all $D \geq 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{Z}$? -/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/monochromatic-quantum-graphs-lean/blob/d3ed1892ef181f5f5f5d61d9b5817f05b53a6675/lean/QuantumLean/FormalConjecturesWrappers.lean#L50-L58"]
theorem eqSystem6_no_solution_ge3_int :
    ∀ D : Nat, D ≥ 3 →
      ¬ ∃ W : WeightsN 6 D ℤ, EqSystemN 6 D W := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- For $N = 8$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{Z}$? -/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/monochromatic-quantum-graphs-lean/blob/d3ed1892ef181f5f5f5d61d9b5817f05b53a6675/lean/QuantumLean/FormalConjecturesWrappers.lean#L60-L67"]
theorem eqSystem8_no_solution_d3_int :
    ¬ ∃ W : WeightsN 8 3 ℤ, EqSystemN 8 3 W := by
  sorry


set_option linter.style.formal_proof_palomar false in
/-- For $N = 10$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{Z}$? -/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/monochromatic-quantum-graphs-lean/blob/d3ed1892ef181f5f5f5d61d9b5817f05b53a6675/lean/QuantumLean/FormalConjecturesWrappers.lean#L69-L76"]
theorem eqSystem10_no_solution_d3_int :
    ¬ ∃ W : WeightsN 10 3 ℤ, EqSystemN 10 3 W := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- For all even $N \geq 6$ and $D \geq 3$, does there exist no solution to the monochromatic
quantum graph equation system over $\mathbb{Z}$? -/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/monochromatic-quantum-graphs-lean/blob/d3ed1892ef181f5f5f5d61d9b5817f05b53a6675/lean/QuantumLean/FormalConjecturesWrappers.lean#L78-L86"]
theorem eqSystem_no_solution_ge6_ge3_int :
    ∀ N D : Nat, N ≥ 6 → Even N → D ≥ 3 →
      ¬ ∃ W : WeightsN N D ℤ, EqSystemN N D W := by
  sorry

/- ## Open conjectures over {-1,0,1} ⊆ ℤ
   (implemented as ℤ-valued weights with a pointwise restriction) -/

set_option linter.style.formal_proof_palomar false in
/-- For $N = 4$ and all $D \geq 4$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{Z}$ with weights in $\{-1, 0, 1\}$?

This follows from the complex version, see `eqSystem4_no_solution_ge4`.
 -/
@[category research solved, question, AMS 5 14 81, formal_proof using formal_conjectures at
"https://github.com/mo271/formal-conjectures/blob/4854c7233c58a7dce45fdd58b1826abf2c9c1a0f/FormalConjectures/Paper/MonochromaticQuantumGraph.lean#L936"]
theorem eqSystem4_no_solution_ge4_trinary_int :
    ∀ D : Nat, D ≥ 4 →
      ¬ ∃ W : WeightsN 4 D ℤ,
          (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
            EqSystemN 4 D W := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- For $N = 6$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{Z}$ with weights in $\{-1, 0, 1\}$? -/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/monochromatic-quantum-graphs-lean/blob/d3ed1892ef181f5f5f5d61d9b5817f05b53a6675/lean/QuantumLean/FormalConjecturesWrappers.lean#L88-L97"]
theorem eqSystem6_no_solution_d3_trinary_int :
    ¬ ∃ W : WeightsN 6 3 ℤ,
        (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
          EqSystemN 6 3 W := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- For $N = 6$ and $D = 5$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{Z}$ with weights in $\{-1, 0, 1\}$? -/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/monochromatic-quantum-graphs-lean/blob/d3ed1892ef181f5f5f5d61d9b5817f05b53a6675/lean/QuantumLean/FormalConjecturesWrappers.lean#L99-L108"]
theorem eqSystem6_no_solution_d5_trinary_int :
    ¬ ∃ W : WeightsN 6 5 ℤ,
        (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
          EqSystemN 6 5 W := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- For $N = 6$ and all $D \geq 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{Z}$ with weights in $\{-1, 0, 1\}$? -/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/monochromatic-quantum-graphs-lean/blob/d3ed1892ef181f5f5f5d61d9b5817f05b53a6675/lean/QuantumLean/FormalConjecturesWrappers.lean#L110-L120"]
theorem eqSystem6_no_solution_ge3_trinary_int :
    ∀ D : Nat, D ≥ 3 →
      ¬ ∃ W : WeightsN 6 D ℤ,
          (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
            EqSystemN 6 D W := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- For $N = 8$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{Z}$ with weights in $\{-1, 0, 1\}$? -/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/monochromatic-quantum-graphs-lean/blob/d3ed1892ef181f5f5f5d61d9b5817f05b53a6675/lean/QuantumLean/FormalConjecturesWrappers.lean#L122-L131"]
theorem eqSystem8_no_solution_d3_trinary_int :
    ¬ ∃ W : WeightsN 8 3 ℤ,
        (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
          EqSystemN 8 3 W := by
  sorry


set_option linter.style.formal_proof_palomar false in
/-- For $N = 10$ and $D = 3$, does there exist no solution to the monochromatic quantum graph
equation system over $\mathbb{Z}$ with weights in $\{-1, 0, 1\}$? -/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/monochromatic-quantum-graphs-lean/blob/d3ed1892ef181f5f5f5d61d9b5817f05b53a6675/lean/QuantumLean/FormalConjecturesWrappers.lean#L133-L142"]
theorem eqSystem10_no_solution_d3_trinary_int :
    ¬ ∃ W : WeightsN 10 3 ℤ,
        (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
          EqSystemN 10 3 W := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- For all even $N \geq 6$ and $D \geq 3$, does there exist no solution to the monochromatic
quantum graph equation system over $\mathbb{Z}$ with weights in $\{-1, 0, 1\}$? -/
@[category research solved, question, AMS 5 14 81,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/monochromatic-quantum-graphs-lean/blob/d3ed1892ef181f5f5f5d61d9b5817f05b53a6675/lean/QuantumLean/FormalConjecturesWrappers.lean#L144-L154"]
theorem eqSystem_no_solution_ge6_ge3_trinary_int :
    ∀ N D : Nat, N ≥ 6 → Even N → D ≥ 3 →
      ¬ ∃ W : WeightsN N D ℤ,
          (∀ e, W e = (-1 : ℤ) ∨ W e = 0 ∨ W e = 1) ∧
            EqSystemN N D W := by
  sorry

end MonochromaticQuantumGraph
