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
# Erdős Problem 1020

*References:*
- [erdosproblems.com/1020](https://www.erdosproblems.com/1020)
- [BDE76] Bollobás, B. and Daykin, D. E. and Erdős, P., *Sets of independent edges of a hypergraph*.
  Quart. J. Math. Oxford Ser. (2) (1976), 25--32.
- [Er65d] Erdős, P., *A problem on independent {$r$}-tuples*. Ann. Univ. Sci. Budapest. Eötvös Sect.
  Math. (1965), 93--95.
- [ErGa59] Erdős, P. and Gallai, T., *On maximal paths and circuits of graphs*. Acta Math. Acad.
  Sci. Hungar. (1959), 337-356 (unbound insert).
- [FLM12] Frankl, Peter and Łuczak, Tomasz and Mieczkowska, Katarzyna, *On matchings in
  hypergraphs*. Electron. J. Combin. (2012), Paper 42, 5.
- [FRR12] Frankl, Peter and Rödl, Vojtech and Ruciński, Andrzej, *On the maximum number of edges in
  a triple system not containing a disjoint family of a given size*. Combin. Probab. Comput. (2012),
  141--148.
- [Fr17] Frankl, Peter, *Proof of the {E}rdős matching conjecture in a new range*. Israel J. Math.
  (2017), 421--430.
- [Fr87] Frankl, Peter, *The shifting technique in extremal set theory*. (1987), 81--110.
- [HLS12] Huang, Hao and Loh, Po-Shen and Sudakov, Benny, *The size of a hypergraph and its matching
  number*. Combin. Probab. Comput. (2012), 442--450.
- [Kl68] Kleitman, Daniel J., *Maximal number of subsets of a finite set no {$k$} of which are
  pairwise disjoint*. J. Combinatorial Theory (1968), 157--163.
- [KoKu23] Kolupaev, Dmitriy and Kupavskii, Andrey, *Erdős matching conjecture for almost perfect
  matchings*. Discrete Math. (2023), Paper No. 113304, 9.
- [LuMi14] Łuczak, Tomasz and Mieczkowska, Katarzyna, *On {E}rdős' extremal problem on matchings in
  hypergraphs*. J. Combin. Theory Ser. A (2014), 178--194.
-/

@[expose] public section

namespace Erdos1020

/-- The maximum number of edges in an `r`-uniform hypergraph on `n` vertices containing no
matching of size `k` (i.e. no `k` pairwise vertex-disjoint edges). -/
noncomputable def f (n r k : ℕ) : ℕ :=
  Hypergraph.extremalNumber n r fun H ↦ ¬ H.HasHypergraphMatching k

/--
Let $f(n;r,k)$ be the maximal number of edges in an $r$-uniform hypergraph which contains no set of $k$ many independent edges.

For all $r\geq 3$, $$f(n;r,k)=\max\left(\binom{rk-1}{r}, \binom{n}{r}-\binom{n-k+1}{r}\right).$$

Note: the source states the formula with no range on `n` or `k`, but some restriction
is needed: e.g. for `r = 3`, `k = 2`, `n = 4` no two disjoint triples fit in `4`
vertices, so the left-hand side is `4.choose 3 = 4` while the right-hand side is
`5.choose 3 = 10`. We require `k ≥ 1` and `n ≥ r*k - 1`: this is the smallest `n`
accommodating the construction counted by the first term (all `r`-subsets of a fixed
`(r*k - 1)`-set), and at `n = r*k - 1` the equality holds trivially, since the complete
`r`-uniform hypergraph has no `k`-matching. The source's commentary likewise calls the
case `n < k*r` trivial.
-/
@[category research open, AMS 5]
theorem erdos_1020 (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  sorry

/-- An admissible `r`-uniform family has at most `f n r k` edges. -/
@[category API, AMS 5]
private lemma card_le_f {n r k : ℕ} {H : Finset (Finset (Fin n))}
    (hH : H ⊆ Finset.univ.powersetCard r) (hno : ¬ H.HasHypergraphMatching k) :
    H.card ≤ f n r k := by
  unfold f Hypergraph.extremalNumber
  apply Finset.le_sup
  simp [hH, hno]

/--
The two classical constructions show that the right-hand side in `erdos_1020` is a lower
bound for `f n r k`: all `r`-subsets of a fixed `(r * k - 1)`-set, and all `r`-subsets
meeting a fixed `(k - 1)`-set. Neither family contains `k` pairwise disjoint edges.
-/
@[category textbook, AMS 5]
theorem erdos_1020.variants.lower_bound (r n k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k := by
  apply max_le
  · -- All `r`-subsets of a fixed `(r * k - 1)`-set.
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (n := r * k - 1) (s := (Finset.univ : Finset (Fin n)))
      (by simpa using hrk)
    have hcard : (S.powersetCard r).card = (r * k - 1).choose r := by
      rw [Finset.card_powersetCard, hS]
    rw [← hcard]
    apply card_le_f
    · intro e he
      simp only [Finset.mem_powersetCard] at he ⊢
      exact ⟨he.1.trans (Finset.subset_univ S), he.2⟩
    · rintro ⟨M, hM, hMk, hdisj⟩
      have hunion : M.biUnion id ⊆ S := by
        intro x hx
        simp only [Finset.mem_biUnion, id_eq] at hx
        obtain ⟨e, heM, hxe⟩ := hx
        have he := hM heM
        simp only [Finset.mem_powersetCard] at he
        exact he.1 hxe
      have hcardU : (M.biUnion id).card = k * r := by
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl (g := fun _ => r) ?_, Finset.sum_const, hMk,
            smul_eq_mul]
          intro e heM
          have he := hM heM
          simp only [Finset.mem_powersetCard] at he
          exact he.2
        · intro e heM g hgM heg
          exact hdisj heM hgM heg
      have hle := Finset.card_le_card hunion
      rw [hcardU, hS, mul_comm k r] at hle
      have : 0 < r * k := Nat.mul_pos hr hk
      omega
  · -- All `r`-subsets meeting a fixed `(k - 1)`-set.
    have hk1 : k - 1 ≤ n := by
      have : k - 1 ≤ r * k - 1 := by
        apply Nat.sub_le_sub_right _ 1
        calc k = 1 * k := (Nat.one_mul k).symm
        _ ≤ r * k := Nat.mul_le_mul_right k hr
      omega
    obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (n := k - 1) (s := (Finset.univ : Finset (Fin n)))
      (by simpa using hk1)
    set H := Finset.univ.powersetCard r |>.filter (fun e => (e ∩ T).Nonempty) with hHdef
    have hcard : H.card = n.choose r - (n - k + 1).choose r := by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.powersetCard r) (p := fun e => (e ∩ T).Nonempty)
      have hnot : (Finset.univ.powersetCard r).filter
            (fun e => ¬ (e ∩ T).Nonempty) = (Finset.univ \ T).powersetCard r := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.not_nonempty_iff_eq_empty]
        constructor
        · rintro ⟨⟨-, hcard⟩, hempty⟩
          refine ⟨?_, hcard⟩
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hxT
          have : x ∈ e ∩ T := Finset.mem_inter.mpr ⟨hx, hxT⟩
          rw [hempty] at this
          exact Finset.notMem_empty x this
        · rintro ⟨hsub, hcard⟩
          refine ⟨⟨Finset.subset_univ e, hcard⟩, ?_⟩
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          rw [Finset.mem_inter] at hx
          have := hsub hx.1
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
          exact this hx.2
      rw [hnot, Finset.card_powersetCard, Finset.card_powersetCard] at hsplit
      simp only [Finset.card_univ, Fintype.card_fin] at hsplit
      have hsdiff : (Finset.univ \ T).card = n - k + 1 := by
        have h1 : (Finset.univ \ T).card = n - (k - 1) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
            Fintype.card_fin, hT]
        rw [h1]
        rcases Nat.exists_eq_succ_of_ne_zero hk.ne' with ⟨m, rfl⟩
        simp only [Nat.add_sub_cancel]
        omega
      rw [hsdiff, ← hHdef] at hsplit
      have hchoose : (n - k + 1).choose r ≤ n.choose r :=
        Nat.choose_le_choose r (by
          rcases Nat.exists_eq_succ_of_ne_zero hk.ne' with ⟨m, rfl⟩
          omega)
      omega
    rw [← hcard]
    apply card_le_f (Finset.filter_subset _ _)
    rintro ⟨M, hM, hMk, hdisj⟩
    -- Each edge of a matching meets `T`, and disjoint edges meet it in distinct points.
    set g : Finset (Fin n) → Option (Fin n) :=
      fun e => if h : (e ∩ T).Nonempty then some (Classical.choose h) else none with hgdef
    have hg : ∀ e ∈ M, ∃ x ∈ T, x ∈ e ∧ g e = some x := by
      intro e heM
      have he := hM heM
      simp only [Finset.mem_filter] at he
      refine ⟨Classical.choose he.2, (Finset.mem_inter.mp (Classical.choose_spec he.2)).2,
        (Finset.mem_inter.mp (Classical.choose_spec he.2)).1, ?_⟩
      simp [hgdef, he.2]
    have hle : M.card ≤ (T.image Option.some).card := by
      apply Finset.card_le_card_of_injOn g
      · intro e heM
        obtain ⟨x, hxT, -, hgx⟩ := hg e heM
        rw [hgx]
        exact Finset.mem_image.mpr ⟨x, hxT, rfl⟩
      · intro e heM g' hgM heq
        obtain ⟨x, -, hxe, hgx⟩ := hg e heM
        obtain ⟨y, -, hyg, hgy⟩ := hg g' hgM
        rw [hgx, hgy] at heq
        have hxy : x = y := Option.some.inj heq
        by_contra hne
        have hdis := hdisj heM hgM hne
        rw [Finset.disjoint_left] at hdis
        exact hdis hxe (hxy ▸ hyg)
    rw [hMk, Finset.card_image_of_injective _ (Option.some_injective _), hT] at hle
    omega

/--
In particular, the hitting-set construction gives `591261 ≤ f 25 8 3`. This is the
second term in the conjectured formula for `r = 8`, `k = 3`, `n = 25`; the matching
upper bound is not asserted here.
-/
@[category textbook, AMS 5]
theorem erdos_1020.variants.lower_bound_25_8_3 : 591261 ≤ f 25 8 3 := by
  have h := erdos_1020.variants.lower_bound 8 25 3 (by norm_num) (by norm_num)
    (by norm_num)
  have hmax : max ((8 * 3 - 1).choose 8) ((25).choose 8 - (25 - 3 + 1).choose 8)
      = 591261 := by decide
  rw [hmax] at h
  exact h

end Erdos1020
