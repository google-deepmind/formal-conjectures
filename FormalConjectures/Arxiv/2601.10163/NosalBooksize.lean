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
# The booksize of Nosal graphs

A graph with `m` edges is *Nosal* if its spectral radius exceeds `√m`. The booksize `bk G` of a
graph `G` is the largest `r` such that `G` contains the book `B_r`, that is, `r` triangles sharing
an edge. Li, Liu and Zhang proved that every Nosal graph has `bk G > √m / 144`, and Zhai, Li and
Lou improved this to `bk G > √m / 9`. The blow-up of the triangular prism shows that the constant
cannot exceed `1 / 3` for graphs with spectral radius `√m`. Li, Liu and Zhang asked whether `1 / 3`
is the optimal constant.

*Reference:* [arxiv/2601.10163](https://arxiv.org/abs/2601.10163)
**Advances on two spectral conjectures regarding booksize of graphs**
by *Mingqing Zhai, Rui Li, Zhenzhen Lou*
-/

@[expose] public section

namespace Arxiv.«2601.10163»

variable {V : Type*}

open Classical in
/-- The spectral radius of `G` exceeds `s`: some unit vector `x` has `xᵀ A x > s`, where `A` is the
adjacency matrix. For a finite graph this says that the largest adjacency eigenvalue is above `s`.
-/
def SpectralRadiusAbove [Fintype V] (G : SimpleGraph V) (s : ℝ) : Prop :=
  ∃ x : V → ℝ, ∑ i, x i ^ 2 = 1 ∧ s < ∑ i, ∑ j, if G.Adj i j then x i * x j else 0

/-- The edge `uv` lies in a book of size `r`: `u` and `v` have at least `r` common neighbours. -/
def HasBookOnEdge (G : SimpleGraph V) (u v : V) (r : ℝ) : Prop :=
  G.Adj u v ∧ r ≤ Nat.card {w : V // G.Adj u w ∧ G.Adj v w}

/-- **Question of Li, Liu and Zhang.** Is `1 / 3` the optimal constant `C` such that every
connected Nosal graph with `m` edges contains a book of size `C √m`? -/
@[category research open, question, AMS 5]
theorem nosal_booksize_one_third (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hρ : SpectralRadiusAbove G (Real.sqrt (Nat.card G.edgeSet))) :
    ∃ u v, HasBookOnEdge G u v (Real.sqrt (Nat.card G.edgeSet) / 3) := by
  sorry

/-- **Zhai, Li and Lou** (Corollary 1.1): every connected Nosal graph with `m` edges has a book of
size more than `√m / 9`. -/
@[category research solved, AMS 5]
theorem nosal_booksize_one_ninth (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hρ : SpectralRadiusAbove G (Real.sqrt (Nat.card G.edgeSet))) :
    ∃ u v, G.Adj u v ∧
      Real.sqrt (Nat.card G.edgeSet) / 9 < Nat.card {w : Fin n // G.Adj u w ∧ G.Adj v w} := by
  sorry

end Arxiv.«2601.10163»
