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
# The Pósa–Seymour conjecture (1962 / 1974)

*References:*
* [Er64] Erdős, P. (1964). "Problem 9." In *Theory of Graphs and its Applications*,
  Proc. Sympos. Smolenice 1963, Publ. House Czechoslovak Acad. Sci., Prague, p. 159.
* [Se74] Seymour, P. D. (1974). "Problem section." In *Combinatorics: Proceedings of the
  British Combinatorial Conference 1973* (T. P. McDonough and V. C. Mavron, eds.),
  London Math. Soc. Lecture Note Ser. 13, Cambridge Univ. Press, pp. 201--202.
* [KSS98] [Komlós, J., Sárközy, G. N., and Szemerédi, E. (1998). "Proof of the Seymour
  conjecture for large graphs."](https://web.cs.wpi.edu/~gsarkozy/Cikkek/10.pdf) *Ann. Comb.* 2 (1), pp. 43--60.
* [CDK11] [Chau, P., DeBiasio, L., and Kierstead, H. A. (2011). "Pósa's conjecture for graphs
  of order at least $2 \times 10^8$."](https://arxiv.org/abs/1104.4367) *Random Structures Algorithms* 39 (4), pp. 507--525.

Dirac's theorem (1952) states that every graph on $n \ge 3$ vertices with minimum degree
$\delta(G) \ge \frac{1}{2} n$ contains a Hamiltonian cycle. Pósa (1962) conjectured that
$\delta(G) \ge \frac{2}{3} n$ forces the square of a Hamiltonian cycle $C_n^2$, and
Seymour (1974) generalized this to all $k \ge 1$: $\delta(G) \ge \frac{k}{k+1} n$ forces
the $k$-th power of a Hamiltonian cycle $C_n^k$.

Komlós, Sárközy, and Szemerédi [KSS98] proved the conjecture for every fixed $k$ and all
sufficiently large $n \ge n_0(k)$, and Chau, DeBiasio, and Kierstead [CDK11] proved Pósa's
conjecture ($k = 2$) for $n \ge 2 \times 10^8$. Both the full Pósa–Seymour conjecture and
Pósa's conjecture for all $n \ge 3$ remain open.
-/

@[expose] public section

open SimpleGraph

namespace PosaSeymourConjecture

/-- The cyclic distance between two indices in `Fin n`, equal to
$\min(|i - j|, n - |i - j|)$. -/
def cyclicDist {n : ℕ} (i j : Fin n) : ℕ :=
  let d := if i.val ≤ j.val then j.val - i.val else i.val - j.val
  min d (n - d)

/-- A finite simple graph `G` on `n = Fintype.card V` vertices **contains the `k`-th power of
a Hamiltonian cycle** if its vertices can be ordered cyclically as $v_0, v_1, \dots, v_{n-1}$
so that any two distinct vertices at cyclic distance at most `k` are adjacent in `G`. -/
def ContainsHamiltonCyclePower {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : Fin (Fintype.card V) ≃ V,
    ∀ i j : Fin (Fintype.card V), i ≠ j → cyclicDist i j ≤ k → G.Adj (f i) (f j)

/--
**The Pósa–Seymour conjecture (Seymour 1974).**

For every integer $k \ge 1$, every finite simple graph $G$ on $n \ge 3$ vertices with minimum
degree $\delta(G) \ge \frac{k}{k+1} n$ (equivalently, $k \cdot n \le (k + 1) \cdot \deg(v)$
for every vertex $v$) contains the $k$-th power of a Hamiltonian cycle.
-/
@[category research open, AMS 5]
theorem posa_seymour_conjecture :
    ∀ (k : ℕ), 1 ≤ k →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      3 ≤ Fintype.card V →
      (∀ v : V, k * Fintype.card V ≤ (k + 1) * G.degree v) →
      ContainsHamiltonCyclePower G k := by
  sorry

/--
**Pósa's conjecture (1962).**

The $k = 2$ case of the Pósa–Seymour conjecture: every finite simple graph $G$ on $n \ge 3$
vertices with minimum degree $\delta(G) \ge \frac{2}{3} n$ contains the square of a
Hamiltonian cycle.

*Reference:* [Er64], [CDK11].
-/
@[category research open, AMS 5]
theorem posa_seymour_conjecture.variants.posa :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      3 ≤ Fintype.card V →
      (∀ v : V, 2 * Fintype.card V ≤ 3 * G.degree v) →
      ContainsHamiltonCyclePower G 2 := by
  sorry

/--
**Komlós–Sárközy–Szemerédi (1998).** For every fixed integer $k \ge 1$, the Pósa–Seymour
conjecture holds for all sufficiently large $n$: there is $n_0 = n_0(k)$ such that every finite
simple graph $G$ on $n \ge n_0$ vertices with $\delta(G) \ge \frac{k}{k+1} n$ contains the
$k$-th power of a Hamiltonian cycle.

*Reference:* [KSS98](https://web.cs.wpi.edu/~gsarkozy/Cikkek/10.pdf).
-/
@[category research solved, AMS 5]
theorem posa_seymour_conjecture.variants.large_n :
    ∀ (k : ℕ), 1 ≤ k → ∃ n₀ : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V →
      (∀ v : V, k * Fintype.card V ≤ (k + 1) * G.degree v) →
      ContainsHamiltonCyclePower G k := by
  sorry

/--
**Chau–DeBiasio–Kierstead (2011).** Pósa's conjecture holds for graphs of order at least
$2 \times 10^8$: every finite simple graph $G$ on $n \ge 2 \times 10^8$ vertices with minimum
degree $\delta(G) \ge \frac{2}{3} n$ contains the square of a Hamiltonian cycle.

*Reference:* [CDK11](https://arxiv.org/abs/1104.4367).
-/
@[category research solved, AMS 5]
theorem posa_seymour_conjecture.variants.posa_large :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      2 * 10 ^ 8 ≤ Fintype.card V →
      (∀ v : V, 2 * Fintype.card V ≤ 3 * G.degree v) →
      ContainsHamiltonCyclePower G 2 := by
  sorry

/-- Cyclic distance is symmetric. -/
@[category API, AMS 5]
lemma cyclicDist_symm {n : ℕ} (i j : Fin n) : cyclicDist i j = cyclicDist j i := by
  unfold cyclicDist
  by_cases h : i.val ≤ j.val
  · by_cases heq : i.val = j.val
    · simp [heq]
    · have hlt : i.val < j.val := lt_of_le_of_ne h heq
      have hnot : ¬ j.val ≤ i.val := not_le.mpr hlt
      simp [h, hnot]
  · have hlt : j.val < i.val := not_le.mp h
    have hle : j.val ≤ i.val := le_of_lt hlt
    simp [h, hle]

/-- Every complete graph contains the $k$-th power of a Hamiltonian cycle for every $k$. -/
@[category test, AMS 5]
theorem containsHamiltonCyclePower_top {V : Type*} [Fintype V] (k : ℕ) :
    ContainsHamiltonCyclePower (⊤ : SimpleGraph V) k := by
  refine ⟨(Fintype.equivFin V).symm, fun i j hij _ => ?_⟩
  exact (Fintype.equivFin V).symm.injective.ne hij

/-- Containing the $k$-th power of a Hamiltonian cycle is monotone in the graph. -/
@[category API, AMS 5]
theorem ContainsHamiltonCyclePower.mono_graph {V : Type*} [Fintype V]
    {G H : SimpleGraph V} {k : ℕ} (hGH : G ≤ H) (hG : ContainsHamiltonCyclePower G k) :
    ContainsHamiltonCyclePower H k := by
  obtain ⟨f, hf⟩ := hG
  exact ⟨f, fun i j hij hd => hGH (hf i j hij hd)⟩

/-- Containing the $k$-th power of a Hamiltonian cycle is antitone in $k$. -/
@[category API, AMS 5]
theorem ContainsHamiltonCyclePower.mono_pow {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hG : ContainsHamiltonCyclePower G k₂) :
    ContainsHamiltonCyclePower G k₁ := by
  obtain ⟨f, hf⟩ := hG
  exact ⟨f, fun i j hij hd => hf i j hij (le_trans hd hk)⟩

/-- Base case $n = k + 1$: if $|V| = k + 1$ and $k \cdot |V| \le (k + 1) \cdot \deg(v)$ for
every vertex $v$, then $G$ is complete and hence contains $C_n^k$. -/
@[category test, AMS 5]
theorem containsHamiltonCyclePower_of_card_eq_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hcard : Fintype.card V = k + 1)
    (hdeg : ∀ v : V, k * Fintype.card V ≤ (k + 1) * G.degree v) :
    ContainsHamiltonCyclePower G k := by
  have htop : G = ⊤ := by
    ext u v
    constructor
    · intro huv
      exact huv.ne
    · intro huv
      have hdu : k ≤ G.degree u := by
        have h1 := hdeg u
        rw [hcard] at h1
        exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using h1) (Nat.succ_pos k)
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
        intro w hw
        rw [Finset.mem_erase]
        exact ⟨((G.mem_neighborFinset u w).mp hw).ne', Finset.mem_univ w⟩
      have hcard_eq : (G.neighborFinset u).card = (Finset.univ.erase u).card := by
        apply le_antisymm (Finset.card_le_card hsub)
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdu
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      have hv_mem : v ∈ G.neighborFinset u := by
        rw [heq, Finset.mem_erase]
        exact ⟨huv.symm, Finset.mem_univ v⟩
      exact (G.mem_neighborFinset u v).mp hv_mem
  rw [htop]
  exact containsHamiltonCyclePower_top k

/-- Tightness check at $n = 4, k = 2$: the 4-cycle $C_4$ has minimum degree $2$ (just below
$\lceil \frac{2}{3} \cdot 4 \rceil = 3$) and does not contain the square of a Hamiltonian
cycle $C_4^2 = K_4$. -/
@[category test, AMS 5]
theorem not_containsHamiltonCyclePower_two_cycle4 :
    let C4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun i j => cyclicDist i j = 1)
    ¬ ContainsHamiltonCyclePower C4 2 := by
  intro C4 ⟨f, hf⟩
  have hadj : ∀ u v : Fin 4, u ≠ v → C4.Adj u v := by
    intro u v huv
    have hne : f.symm u ≠ f.symm v := f.symm.injective.ne huv
    have hdist : cyclicDist (f.symm u) (f.symm v) ≤ 2 := by
      unfold cyclicDist
      have hu := (f.symm u).isLt
      have hv := (f.symm v).isLt
      dsimp only
      have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
      generalize (f.symm u).val = a at hu ⊢
      generalize (f.symm v).val = b at hv ⊢
      rw [hcard] at hu hv ⊢
      split_ifs <;> omega
    have h := hf (f.symm u) (f.symm v) hne hdist
    simpa using h
  have h02 : C4.Adj (0 : Fin 4) (2 : Fin 4) := hadj 0 2 (by decide)
  have hdist02 : cyclicDist (0 : Fin 4) (2 : Fin 4) = 2 := by decide
  have hdist20 : cyclicDist (2 : Fin 4) (0 : Fin 4) = 2 := by decide
  rcases h02 with ⟨_, hrel | hrel⟩
  · omega
  · omega

end PosaSeymourConjecture
