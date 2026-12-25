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
# The Aharoni–Berger rainbow matching conjecture (2009)

In 2009, Ron Aharoni and Eli Berger conjectured that in any bipartite multigraph whose edge set is
partitioned into $n$ matchings of size $n + 1$, there exists a rainbow matching of size $n$
(containing one edge from each matching). This generalizes the Ryser–Brualdi–Stein conjecture on
transversals in Latin squares.

A greedy argument shows that matchings of size $2n - 1$ suffice. Pokrovskiy (2018) proved an
asymptotic version showing that matchings of size $n + o(n)$ suffice, improving the earlier bound
$3n/2 + o(n)$ of Clemens–Ehrenmüller (2016). Munhá Correia–Pokrovskiy–Sudakov (2023) subsequently
improved the error term to $n^{3/4}$, while the exact bound $n + 1$ remains open.

*References:*
* [AB09] Aharoni, R. and Berger, E. (2009). "Rainbow matchings in $r$-partite $r$-graphs."
  *Electron. J. Combin.* 16(1), #R119, Conjecture 2.4.
* [Po18] Pokrovskiy, A. (2018). "An approximate version of a conjecture of Aharoni and Berger."
  *Adv. Math.* 333, pp. 1197–1241. [arXiv:1609.06346](https://arxiv.org/abs/1609.06346)
* [MPS23] Munhá Correia, D., Pokrovskiy, A. and Sudakov, B. (2023). "Short proofs of rainbow
  matching results." *Int. Math. Res. Not.* 2023(14), pp. 12441–12476.
  [arXiv:2108.07734](https://arxiv.org/abs/2108.07734)
-/

@[expose] public section

open Finset

namespace AharoniBergerConjecture

/-- A finite set of edges `M ⊆ A × B` in a bipartite graph is a matching if no two distinct edges
share an endpoint in `A` or in `B`. -/
def IsBipartiteMatching {A B : Type*} (M : Finset (A × B)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → e₁ = e₂

/-- A family of `n` matchings `M : Fin n → Finset (A × B)` in a bipartite multigraph (different
color classes may share the same pair `(a, b)`) admits a rainbow matching of size `n` if one can
select an edge `f i ∈ M i` for each color `i` such that the selected edges are pairwise
vertex-disjoint. -/
def HasRainbowMatching {A B : Type*} {n : ℕ} (M : Fin n → Finset (A × B)) : Prop :=
  ∃ f : Fin n → A × B,
    (∀ i, f i ∈ M i) ∧
    (∀ i j, i ≠ j → (f i).1 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2)

/--
**The Aharoni–Berger conjecture (2009).**

Every family of $n$ matchings of size at least $n + 1$ in a bipartite multigraph has a rainbow
matching of size $n$ [AB09, Conjecture 2.4].
-/
@[category research open, AMS 5]
theorem aharoni_berger_conjecture :
    ∀ {A B : Type*} (n : ℕ) (M : Fin n → Finset (A × B)),
      (∀ i, IsBipartiteMatching (M i)) →
      (∀ i, n + 1 ≤ (M i).card) →
      HasRainbowMatching M := by
  sorry

/-- For `n = 0`, the conjecture holds vacuously. -/
@[category test, AMS 5]
theorem aharoni_berger_zero {A B : Type*} (M : Fin 0 → Finset (A × B)) :
    HasRainbowMatching M :=
  ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- For `n = 1`, any single nonempty matching has a rainbow matching of size `1`. -/
@[category test, AMS 5]
theorem aharoni_berger_one {A B : Type*} (M : Fin 1 → Finset (A × B))
    (hcard : 1 ≤ (M 0).card) : HasRainbowMatching M := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (M 0).card)
  refine ⟨fun _ => e, fun i => ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  simpa [Subsingleton.elim i 0] using he

/-- In a matching `M`, at most two edges share an endpoint with a given edge `e`. -/
@[category API, AMS 5]
theorem card_filter_conflicts_le_two {A B : Type*} [DecidableEq A] [DecidableEq B]
    {M : Finset (A × B)} (hM : IsBipartiteMatching M) (e : A × B) :
    (M.filter (fun x => x.1 = e.1 ∨ x.2 = e.2)).card ≤ 2 := by
  have hsub : M.filter (fun x => x.1 = e.1 ∨ x.2 = e.2) ⊆
      M.filter (fun x => x.1 = e.1) ∪ M.filter (fun x => x.2 = e.2) := by
    intro x hx
    simp only [mem_filter, mem_union] at hx ⊢
    rcases hx.2 with h1 | h2
    · exact Or.inl ⟨hx.1, h1⟩
    · exact Or.inr ⟨hx.1, h2⟩
  have h1 : (M.filter (fun x => x.1 = e.1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [mem_filter] at hx hy
    exact hM x hx.1 y hy.1 (Or.inl (hx.2.trans hy.2.symm))
  have h2 : (M.filter (fun x => x.2 = e.2)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [mem_filter] at hx hy
    exact hM x hx.1 y hy.1 (Or.inr (hx.2.trans hy.2.symm))
  calc (M.filter (fun x => x.1 = e.1 ∨ x.2 = e.2)).card
      ≤ (M.filter (fun x => x.1 = e.1) ∪ M.filter (fun x => x.2 = e.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (M.filter (fun x => x.1 = e.1)).card + (M.filter (fun x => x.2 = e.2)).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add h1 h2
    _ = 2 := rfl

/-- For `n = 2`, any two matchings of size at least `3` have a rainbow matching of size `2`. -/
@[category test, AMS 5]
theorem aharoni_berger_two {A B : Type*} [DecidableEq A] [DecidableEq B]
    (M : Fin 2 → Finset (A × B))
    (hM : ∀ i, IsBipartiteMatching (M i))
    (hcard : ∀ i, 3 ≤ (M i).card) :
    HasRainbowMatching M := by
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by have := hcard 0; omega : 0 < (M 0).card)
  let bad := (M 1).filter (fun x => x.1 = e₀.1 ∨ x.2 = e₀.2)
  have hbad : bad.card ≤ 2 := card_filter_conflicts_le_two (hM 1) e₀
  have hgood : 0 < ((M 1) \ bad).card := by
    have hsub : bad ⊆ M 1 := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub]
    have := hcard 1
    omega
  obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hgood
  rw [Finset.mem_sdiff] at he₁
  have hdisj : e₁.1 ≠ e₀.1 ∧ e₁.2 ≠ e₀.2 := by
    by_contra h
    apply he₁.2
    rw [Finset.mem_filter]
    refine ⟨he₁.1, ?_⟩
    tauto
  refine ⟨![e₀, e₁], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact he₀
    · exact he₁.1
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨hdisj.1.symm, hdisj.2.symm⟩
    · exact hdisj
    · exact (hij rfl).elim

/-- **Sharpness at `n = 2`:** the threshold `n + 1` cannot be reduced to `n`. The two
perfect matchings `{(0,0), (1,1)}` and `{(0,1), (1,0)}` of $C_4$ each have size `2` but admit
no rainbow matching of size `2`. -/
@[category test, AMS 5]
theorem aharoni_berger_sharp_two :
    ∃ M : Fin 2 → Finset (Fin 2 × Fin 2),
      (∀ i, IsBipartiteMatching (M i)) ∧
      (∀ i, (M i).card = 2) ∧
      ¬ HasRainbowMatching M := by
  let M : Fin 2 → Finset (Fin 2 × Fin 2) :=
    ![{(0, 0), (1, 1)}, {(0, 1), (1, 0)}]
  refine ⟨M, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> (dsimp [IsBipartiteMatching, M]; decide)
  · intro i
    fin_cases i <;> decide
  · rintro ⟨f, hf, hdisj⟩
    have h0 : f 0 ∈ M 0 := hf 0
    have h1 : f 1 ∈ M 1 := hf 1
    have hne : (f 0).1 ≠ (f 1).1 ∧ (f 0).2 ≠ (f 1).2 := hdisj 0 1 (by decide)
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_insert, mem_singleton] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [h0, h1] at hne

/-- **Greedy bound:** any family of `n` matchings `M 0, ..., M (n - 1)` where `M i` has size
at least `2 * i + 1` admits a rainbow matching of size `n`. In particular, `n` matchings of
size `2 * n - 1` always have a rainbow matching of size `n`. -/
@[category research solved, AMS 5]
theorem aharoni_berger_greedy_bound {A B : Type*} [DecidableEq A] [DecidableEq B] :
    ∀ (n : ℕ) (M : Fin n → Finset (A × B)),
      (∀ i, IsBipartiteMatching (M i)) →
      (∀ i, 2 * i.val + 1 ≤ (M i).card) →
      HasRainbowMatching M := by
  sorry

end AharoniBergerConjecture
