/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 128

*References:*
- [erdosproblems.com/128](https://www.erdosproblems.com/128)
- [KS06] P. Keevash and B. Sudakov, *Sparse halves in triangle-free graphs*,
  J. Combin. Theory Ser. B **96** (2006), no. 4, 614–620,
  [doi:10.1016/j.jctb.2005.11.003](https://doi.org/10.1016/j.jctb.2005.11.003).
- [Ra22] A. A. Razborov, *More about sparse halves in triangle-free graphs*,
  Sb. Math. **213** (2022), no. 1, 109–128,
  [doi:10.1070/SM9615](https://doi.org/10.1070/SM9615).
-/

@[expose] public section

variable {V : Type*} {G : SimpleGraph V} [Fintype V]

namespace Erdos128

/--
Let G be a graph with n vertices such that every induced subgraph on ≥ $n/2$
vertices has more than $n^2/50$ edges. Must G contain a triangle?
-/
@[category research open, question, AMS 5]
theorem erdos_128 :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  sorry

/--
Unconditional all-$n$ $1/39$ sparse-halves theorem for Erdős Problem 128: if every induced
subgraph of $G$ on at least $\lfloor n/2 \rfloor$ vertices has more than $n^2 / 39$ edges, then
$G$ contains a triangle.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000057&version=1"]
theorem erdos_128.variants.constant_39 (V : Type) [Fintype V] (G : SimpleGraph V)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      39 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3 := by
  sorry

/--
Razborov [Ra22, Theorem 1] proved that every triangle-free graph on $n$ vertices has an induced
subgraph on $\lfloor n/2 \rfloor$ vertices with at most $(27/1024) n^2$ edges (exact for all
finite $n$ by balanced blow-up scaling and pair-transfer rounding). Equivalently, if every induced
subgraph on at least $\lfloor n/2 \rfloor$ vertices has more than $(27/1024) n^2$ edges, then $G$
contains a triangle.
-/
@[category research solved, AMS 5]
theorem erdos_128.variants.constant_1024_27 (V : Type) [Fintype V] (G : SimpleGraph V)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      1024 * (G.induce V').edgeSet.ncard > 27 * Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3 := by
  sorry

/--
Dense-graph case of Erdős Problem 128 [KS06; Ra22]: if $G$ has edge density at least $2/5$
(equivalently, $5\,e(G) \ge n^2$) and every induced subgraph on at least $\lfloor n/2 \rfloor$
vertices has more than $n^2 / 50$ edges, then $G$ contains a triangle.
-/
@[category research solved, AMS 5]
theorem erdos_128.variants.dense_two_fifths (V : Type) [Fintype V] (G : SimpleGraph V)
    (hG : Fintype.card V ^ 2 ≤ 5 * G.edgeSet.ncard)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3 := by
  sorry

/--
Induced-$2K_2$-free case of Erdős Problem 128 [Ra22, Theorem 3]: if $G$ contains no induced
matching of size two and every induced subgraph on at least $\lfloor n/2 \rfloor$ vertices has
more than $n^2 / 50$ edges, then $G$ contains a triangle.
-/
@[category research solved, AMS 5]
theorem erdos_128.variants.induced_2K2_free (V : Type) [Fintype V] (G : SimpleGraph V)
    (h2K2 : ¬ ∃ a b c d : V,
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3 := by
  sorry

/--
Large-independent-set case of Erdős Problem 128 [Ra22]: if $G$ has an independent set of size at
least $2n/5$ and every induced subgraph on at least $\lfloor n/2 \rfloor$ vertices has more than
$n^2 / 50$ edges, then $G$ contains a triangle.
-/
@[category research solved, AMS 5]
theorem erdos_128.variants.indep_two_fifths (V : Type) [Fintype V] (G : SimpleGraph V)
    (hindep : ∃ A : Set V, G.IsIndepSet A ∧ 2 * Fintype.card V ≤ 5 * A.ncard)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3 := by
  sorry

/--
Sparse-graph case of Erdős Problem 128 extending [Ra22, Theorem 4] to edge density at most
$3/16$ (equivalently, $32\,e(G) \le 3 n^2$): if $32\,e(G) \le 3 n^2$ and every induced subgraph on
at least $\lfloor n/2 \rfloor$ vertices has more than $n^2 / 50$ edges, then $G$ contains a
triangle.
-/
@[category research solved, AMS 5]
theorem erdos_128.variants.sparse_three_sixteenths (V : Type) [Fintype V] (G : SimpleGraph V)
    (hG : 32 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2)
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3 := by
  sorry

/--
Odd-girth at least $7$ ($C_5$-free) case of Erdős Problem 128: if $G$ contains no $5$-cycle and
every induced subgraph on at least $\lfloor n/2 \rfloor$ vertices has more than $n^2 / 50$ edges,
then $G$ contains a triangle.
-/
@[category research solved, AMS 5]
theorem erdos_128.variants.odd_girth_seven (V : Type) [Fintype V] (G : SimpleGraph V)
    (hC5 : ¬ ∃ v : Fin 5 → V, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1)))
    (hdense : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3 := by
  sorry

end Erdos128
