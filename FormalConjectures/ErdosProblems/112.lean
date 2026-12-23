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

/-- If $3^{a+b+c} \le N$, then $N$ satisfies the condition that defines $R(a,b,c)$. -/
@[category API, AMS 5]
theorem exists_isMono_of_three_pow_le {a b c N : ℕ} (hN : 3 ^ (a + b + c) ≤ N)
    (col : Sym2 (Fin N) → Fin 3) : ∃ s : Finset (Fin N),
      (s.card = a ∧ IsMono col 0 s) ∨ (s.card = b ∧ IsMono col 1 s) ∨
        (s.card = c ∧ IsMono col 2 s) := by
  obtain ⟨i, s, -, hs, hm⟩ := Combinatorics.exists_monochromatic_of_three_pow_le_card col
    ![a, b, c] Finset.univ (by simpa using hN)
  fin_cases i
  · exact ⟨s, .inl ⟨hs, hm⟩⟩
  · exact ⟨s, .inr (.inl ⟨hs, hm⟩)⟩
  · exact ⟨s, .inr (.inr ⟨hs, hm⟩)⟩

/-- If $N$ satisfies the condition that defines $R(n,m,m)$, then every directed graph on $N$
vertices contains an independent set of size $n$ or a transitive tournament of size $m$.
The proof colours a pair `0` if it has no arc, `1` if it has the arc from its smaller to its
larger vertex, and `2` otherwise. -/
@[category API, AMS 5]
theorem erdosRadoProperty_of_forall_exists_isMono {n m N : ℕ}
    (h : ∀ col : Sym2 (Fin N) → Fin 3, ∃ s : Finset (Fin N),
      (s.card = n ∧ IsMono col 0 s) ∨ (s.card = m ∧ IsMono col 1 s) ∨
        (s.card = m ∧ IsMono col 2 s)) :
    ErdosRadoProperty n m N := by
  intro G
  obtain ⟨s, ⟨hc, hm⟩ | ⟨hc, hm⟩ | ⟨hc, hm⟩⟩ := h G.orderColouring
  · exact .inl ⟨s, hc, Digraph.isIndepSet_of_orderColouring_eq_zero hm⟩
  · obtain ⟨l, hl, hl'⟩ := Digraph.exists_list_of_orderColouring_eq_one hm
    exact .inr ⟨l, hl.trans hc, hl'⟩
  · obtain ⟨l, hl, hl'⟩ := Digraph.exists_list_of_orderColouring_eq_two hm
    exact .inr ⟨l, hl.trans hc, hl'⟩

/-- Every directed graph on $3^{n+2m}$ vertices contains an independent set of size $n$ or a
transitive tournament of size $m$. -/
@[category API, AMS 5]
theorem erdosRadoProperty_three_pow (n m : ℕ) : ErdosRadoProperty n m (3 ^ (n + 2 * m)) :=
  erdosRadoProperty_of_forall_exists_isMono
    (exists_isMono_of_three_pow_le (by rw [two_mul, add_assoc]))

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
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000257"]
theorem erdos_112.variants.erdos_rado (n m : ℕ) (hn : 2 ≤ n) :
    (dirRamsey n m : ℝ) ≤ (2 ^ (m - 1) * ((n : ℝ) - 1) ^ m + n - 2) / (2 * n - 3) := by
  sorry

/-- Larson and Mitchell [LaMi97] proved $k(n,3) \leq n^2$; see also [IRW21]. -/
@[category research solved, AMS 5]
theorem erdos_112.variants.larson_mitchell (n : ℕ) : dirRamsey n 3 ≤ n ^ 2 := by
  refine Nat.sInf_le fun G ↦ ?_
  obtain ⟨s, -, hs, hi⟩ | h :=
    G.exists_isIndepSet_or_exists_list_of_sq_le_card n Finset.univ (by simp)
  · exact .inl ⟨s, hs, hi⟩
  · exact .inr h

/-- Hunter observed the lower bound $R(n,m) \leq k(n,m)$. -/
@[category research solved, AMS 5]
theorem erdos_112.variants.ramsey_le (n m : ℕ) : SimpleGraph.classicalRamsey n m ≤ dirRamsey n m := by
  refine Nat.sInf_le fun C ↦ ?_
  have h : ErdosRadoProperty n m (dirRamsey n m) :=
    Nat.sInf_mem (s := {N | ErdosRadoProperty n m N}) ⟨_, erdosRadoProperty_three_pow n m⟩
  rcases h ⟨Cᶜ.Adj⟩ with ⟨s, hs, hind⟩ | ⟨l, hl, hnd, hpw⟩
  · exact .inl (C.completeGraph_isContained_of_isIndepSet_mk_compl hs hind)
  · exact .inr (Cᶜ.completeGraph_isContained_of_pairwise hl hnd hpw)

/-- Hunter observed the upper bound $k(n,m) \leq R(n,m,m)$. -/
@[category research solved, AMS 5]
theorem erdos_112.variants.le_ramsey3 (n m : ℕ) : dirRamsey n m ≤ ramsey3 n m m := by
  exact Nat.sInf_le (erdosRadoProperty_of_forall_exists_isMono
    (Nat.sInf_mem (s := {N | ∀ col : Sym2 (Fin N) → Fin 3, ∃ s : Finset (Fin N),
      (s.card = n ∧ IsMono col 0 s) ∨ (s.card = m ∧ IsMono col 1 s) ∨
        (s.card = m ∧ IsMono col 2 s)}) ⟨_, exists_isMono_of_three_pow_le le_rfl⟩))

/-- Hunter's bound $k(n,m) \leq R(n,m,m)$ gives $k(n,m) \leq 3^{n+2m}$. -/
@[category research solved, AMS 5]
theorem erdos_112.variants.le_three_pow (n m : ℕ) : dirRamsey n m ≤ 3 ^ (n + 2 * m) := by
  exact Nat.sInf_le (erdosRadoProperty_three_pow n m)

end Erdos112
