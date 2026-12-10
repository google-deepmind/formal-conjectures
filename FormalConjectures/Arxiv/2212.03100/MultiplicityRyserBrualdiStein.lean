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
# Splitting matchings and the Ryser–Brualdi–Stein conjecture for multisets

*Reference:* [arXiv:2212.03100](https://arxiv.org/abs/2212.03100)

**Splitting matchings and the Ryser-Brualdi-Stein conjecture for multisets**
by *Michael Anastos, David Fabian, Alp Müyesser, Tibor Szabó*

Edge-decompositions of the complete bipartite graph `K_{n,n}` into `n` perfect matchings
`M₁, …, Mₙ` are the same as Latin squares: `Mc` is the set of cells carrying the symbol `c`.
The multiplicity Ryser–Brualdi–Stein conjecture (Conjecture 1.4) says that for every such
decomposition and all `a₁, …, aₙ ≥ 0` with `∑ aᵢ = n - 1` there is a matching `M` with
`|M ∩ Mᵢ| = aᵢ` for all `i`. Taking `aᵢ = 1` for `i < n` and `aₙ = 0` recovers the
Ryser–Brualdi–Stein conjecture.
-/

@[expose] public section

namespace Arxiv.«2212.03100»

/-- A Latin square of order `n` with symbols in `Fin n`: every row and every column is a
permutation of the symbols. -/
def IsLatinSquare {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ ∀ j, Function.Bijective (fun i => L i j)

/-- A set of cells of an `n × n` grid is a matching of `K_{n,n}` if no two cells share a row or
a column. -/
def IsCellMatching {n : ℕ} (M : Finset (Fin n × Fin n)) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2

/-- **Conjecture 1.4** (multiplicity Ryser–Brualdi–Stein conjecture). Let `L` be a Latin square of
order `n`, so that the symbol classes `Mc = {(i, j) | L i j = c}` decompose `K_{n,n}` into `n`
perfect matchings. If `a : Fin n → ℕ` satisfies `∑ c, a c = n - 1`, then there is a matching `M`
with `|M ∩ Mc| = a c` for every `c`. -/
@[category research open, AMS 5]
theorem multiplicity_ryser_brualdi_stein (n : ℕ) (L : Fin n → Fin n → Fin n)
    (hL : IsLatinSquare L) (a : Fin n → ℕ) (ha : ∑ c, a c = n - 1) :
    ∃ M : Finset (Fin n × Fin n), IsCellMatching M ∧
      ∀ c, (M.filter fun x => L x.1 x.2 = c).card = a c := by
  sorry

end Arxiv.«2212.03100»
