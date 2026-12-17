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
# Erdős Problem 112

*References:*
- [erdosproblems.com/112](https://www.erdosproblems.com/112)
- [ErRa67] Erdős, P. and Rado, R., *Partition relations and transitivity domains of binary
  relations*. J. London Math. Soc. (1967), 624-633.
  [Paper](https://users.renyi.hu/~p_erdos/1967-19.pdf)
- [LaMi97] Larson, Jean A. and Mitchell, William J., *On a problem of Erdős and Rado*. Ann.
  Comb. (1997), 245-252. [DOI](https://doi.org/10.1007/BF02558478)
- [IRW21] Ihringer, F., Rajendraprasad, D. and Weinert, T., *New bounds on the Ramsey number
  $r(I_m,L_n)$*. Discrete Math. 344 (2021), 112268. [arXiv:1707.09556](https://arxiv.org/abs/1707.09556)

A directed graph is a `Digraph`. Loops and 2-cycles are allowed. This does not change
$k(n,m)$: deleting one arc of every 2-cycle keeps the independent sets and can only destroy
transitive tournaments.
-/

@[expose] public section

namespace Erdos112

variable {V : Type*}

/-- `s` is independent in the underlying simple graph that records an edge whenever
either orientation is present in `G`. -/
def IsIndep (G : Digraph V) (s : Finset V) : Prop :=
  G.toSimpleGraphInclusive.IsIndepSet (s : Set V)

/-- The list `l` spans a transitive tournament in `G`: its vertices are distinct and every
earlier vertex has an arc to every later vertex. The tournament need not be induced. -/
def IsTransTournament (G : Digraph V) (l : List V) : Prop :=
  l.Nodup ∧ l.Pairwise G.Adj

/-- Every directed graph on `N` vertices contains an independent set of size `n` or a
transitive tournament of size `m`. -/
def ErdosRadoProperty (n m N : ℕ) : Prop :=
  ∀ G : Digraph (Fin N),
    (∃ s : Finset (Fin N), s.card = n ∧ IsIndep G s) ∨
    (∃ l : List (Fin N), l.length = m ∧ IsTransTournament G l)

/-- $k(n,m)$: the least $N$ such that every directed graph on $N$ vertices contains an
independent set of size $n$ or a transitive tournament of size $m$. -/
noncomputable def dirRamsey (n m : ℕ) : ℕ := sInf {N | ErdosRadoProperty n m N}

/-- `s` is monochromatic of colour `i` for the edge colouring `col`. -/
def IsMono (col : Sym2 V → Fin 3) (i : Fin 3) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → col s(x, y) = i

/-- The three-colour Ramsey number $R(a,b,c)$. -/
noncomputable def ramsey3 (a b c : ℕ) : ℕ :=
  sInf {N | ∀ col : Sym2 (Fin N) → Fin 3, ∃ s : Finset (Fin N),
    (s.card = a ∧ IsMono col 0 s) ∨ (s.card = b ∧ IsMono col 1 s) ∨
      (s.card = c ∧ IsMono col 2 s)}

def erdos_112.answer : ℕ → ℕ → ℕ := sorry

/--
Let $k=k(n,m)$ be the minimum number such that any directed graph on $k$ vertices must contain
either an independent set of size $n$ or a transitive tournament of size $m$. Determine
$k(n,m)$.
-/
@[category research open, question value, AMS 5]
theorem erdos_112 : dirRamsey = erdos_112.answer := by
  sorry

/--
Erdős and Rado [ErRa67] proved
$$k(n,m) \leq \frac{2^{m-1}(n-1)^m+n-2}{2n-3}.$$
-/
@[category research solved, AMS 5]
theorem erdos_112.variants.erdos_rado (n m : ℕ) (hn : 2 ≤ n) :
    (dirRamsey n m : ℝ) ≤ (2 ^ (m - 1) * ((n : ℝ) - 1) ^ m + n - 2) / (2 * n - 3) := by
  sorry

/-- Larson and Mitchell [LaMi97] proved $k(n,3) \leq n^2$; see also [IRW21]. -/
@[category research solved, AMS 5]
theorem erdos_112.variants.larson_mitchell (n : ℕ) : dirRamsey n 3 ≤ n ^ 2 := by
  sorry

/-- Hunter observed the lower bound $R(n,m) \leq k(n,m)$. -/
@[category research solved, AMS 5]
theorem erdos_112.variants.ramsey_le (n m : ℕ) : SimpleGraph.classicalRamsey n m ≤ dirRamsey n m := by
  sorry

/-- Hunter observed the upper bound $k(n,m) \leq R(n,m,m)$. -/
@[category research solved, AMS 5]
theorem erdos_112.variants.le_ramsey3 (n m : ℕ) : dirRamsey n m ≤ ramsey3 n m m := by
  sorry

/-- Hunter's bound $k(n,m) \leq R(n,m,m)$ gives $k(n,m) \leq 3^{n+2m}$. -/
@[category research solved, AMS 5]
theorem erdos_112.variants.le_three_pow (n m : ℕ) : dirRamsey n m ≤ 3 ^ (n + 2 * m) := by
  sorry

def erdos_112.variants.k_3_3.answer : ℕ := sorry

def erdos_112.variants.k_3_4.answer : ℕ := sorry

/-- Determine $k(3,3)$. -/
@[category research open, question value, AMS 5]
theorem erdos_112.variants.k_3_3 : dirRamsey 3 3 = erdos_112.variants.k_3_3.answer := by
  sorry

/-- Determine $k(3,4)$. -/
@[category research open, question value, AMS 5]
theorem erdos_112.variants.k_3_4 : dirRamsey 3 4 = erdos_112.variants.k_3_4.answer := by
  sorry

/-- The least number of vertices forcing an independent $n$-set or a directed path
on $m$ distinct vertices. -/
noncomputable def dirPathRamsey (n m : ℕ) : ℕ :=
  sInf {N | ∀ G : Digraph (Fin N),
    (∃ s : Finset (Fin N), s.card = n ∧ IsIndep G s) ∨
    ∃ f : Fin m → Fin N, Function.Injective f ∧
      ∀ i j, j.val = i.val + 1 → G.Adj (f i) (f j)}

/-- Hunter and Steiner observed that the directed-path variant has forcing threshold
$(n-1)(m-1)+1$. The product alone is the largest avoiding size. -/
@[category research solved, AMS 5]
theorem erdos_112.variants.hunter_steiner (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    dirPathRamsey n m = (n - 1) * (m - 1) + 1 := by
  sorry

end Erdos112
