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
# Stanley's matroid $h$-vector conjecture (1977)

Let $M$ be a finite matroid of rank $r$. Its independence complex has $f$-vector
$f_i(M) = |\{I \subseteq E(M) : I \text{ independent}, |I| = i\}|$ ($0 \le i \le r$) and
$h$-vector
$$h_k(M) = \sum_{i=0}^k (-1)^{k-i} \binom{r - i}{k - i} f_i(M) \qquad (0 \le k \le r).$$

A sequence of natural numbers is a **pure $O$-sequence** if it is the degree sequence of a finite
pure order ideal of monomials (a nonempty finite set of monomials closed under divisibility whose
maximal elements all have the same degree).

Richard Stanley conjectured in 1977 [St77] that the $h$-vector of every finite matroid is a pure
$O$-sequence. Known special cases include cographic matroids (Merino [Me01]), lattice-path
matroids (Schweig [Sc10]), paving matroids (Merino et al. [MNRV12]), cotransversal matroids
(Oh [Oh13]), matroids of rank at most $3$ (Hà, Stokes and Zanello [HSZ13]), and matroids of rank
$4$ (Klee and Samper [KS15]); the general conjecture remains open.

*References:*
* [St77] Stanley, R. P. (1977). "Cohen–Macaulay complexes." In *Higher Combinatorics*,
  NATO Adv. Study Inst. Ser. C 31, Reidel, pp. 51--62.
* [Me01] Merino, C. (2001). "The chip firing game and matroid complexes." *Discrete Math. Theor.
  Comput. Sci.* Proc. AA (DM-CCG), pp. 245--255.
* [Sc10] Schweig, J. (2010). "On the $h$-vector of a lattice path matroid." *Electron. J. Combin.*
  17(1), Note 3.
* [BMMNZ12] Boij, M., Migliore, J. C., Miró-Roig, R. M., Nagel, U. and Zanello, F. (2012).
  *On the Shape of a Pure O-Sequence*. Mem. Amer. Math. Soc. 218, No. 1024.
* [MNRV12] Merino, C., Noble, S. D., Ramírez-Ibáñez, M. and Villarroel-Flores, R. (2012).
  "On the structure of the $h$-vector of a paving matroid." *European J. Combin.* 33,
  pp. 1787--1799.
* [HSZ13] Hà, H. T., Stokes, E. and Zanello, F. (2013). "Pure $O$-sequences and matroid
  $h$-vectors." *Ann. Comb.* 17, pp. 495--508. [arXiv:1006.0325](https://arxiv.org/abs/1006.0325)
* [Oh13] Oh, S. (2013). "Generalized permutohedra, $h$-vectors of cotransversal matroids and pure
  $O$-sequences." *Electron. J. Combin.* 20(3), Paper 14.
* [KS15] Klee, S. and Samper, J. A. (2015). "Lexicographic shellability, matroids, and pure order
  ideals." *Adv. in Appl. Math.* 67, pp. 1--19.
-/

@[expose] public section

open Finset

namespace StanleyMatroidHVectorConjecture

/-- The total degree of a monomial `m : Fin d → ℕ`, given by the sum of its exponents. -/
def monomialDegree {d : ℕ} (m : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, m j

/-- A finite set `O` of monomials in `d` variables is a **pure order ideal of degree `s`** if
it is nonempty, closed under divisibility (`m' ≤ m`), and every maximal element of `O` has
total degree `s`. -/
def IsPureOrderIdeal {d : ℕ} (O : Finset (Fin d → ℕ)) (s : ℕ) : Prop :=
  O.Nonempty ∧
  (∀ m ∈ O, ∀ m' : Fin d → ℕ, m' ≤ m → m' ∈ O) ∧
  (∀ m ∈ O, (∀ m' ∈ O, m ≤ m' → m' = m) → monomialDegree m = s)

/-- The `i`-th entry of the **$f$-vector** of a finite matroid `M`: the number of independent
subsets of `E` of cardinality `i`. -/
noncomputable def fVector {E : Type*} [Fintype E] [DecidableEq E] (M : Matroid E) (i : ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter fun I : Finset E => M.Indep (I : Set E) ∧ I.card = i).card

/-- The `k`-th entry of the **$h$-vector** of a finite matroid `M` of rank `r = M.eRank.toNat`,
defined by $h_k(M) = \sum_{i=0}^k (-1)^{k-i} \binom{r - i}{k - i} f_i(M)$. -/
noncomputable def hVector {E : Type*} [Fintype E] [DecidableEq E] (M : Matroid E) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ (k - i) * ((M.eRank.toNat - i).choose (k - i) : ℤ) * (fVector M i : ℤ)

/--
**Stanley's matroid $h$-vector conjecture (1977).**

For every finite matroid $M$ of rank $r$, the $h$-vector $(h_0(M), h_1(M), \dots, h_r(M))$ is a
pure $O$-sequence: there exist $d, s \in \mathbb{N}$ with $s \le r$ and a pure order ideal of
monomials $\mathcal{O}$ of degree $s$ in $d$ variables such that for every $0 \le k \le r$,
$h_k(M)$ equals the number of monomials of degree $k$ in $\mathcal{O}$.
-/
@[category research open, AMS 5]
theorem stanley_matroid_hvector_conjecture :
    ∀ (n : ℕ) (M : Matroid (Fin n)),
      ∃ (d s : ℕ) (O : Finset (Fin d → ℕ)),
        IsPureOrderIdeal O s ∧ s ≤ M.eRank.toNat ∧
        ∀ k ≤ M.eRank.toNat, hVector M k = ((O.filter fun m => monomialDegree m = k).card : ℤ) := by
  sorry

/-- Every pure order ideal contains the zero monomial, so it has exactly one monomial of
degree $0$. -/
@[category API, AMS 5]
lemma isPureOrderIdeal_card_degree_zero {d s : ℕ} {O : Finset (Fin d → ℕ)}
    (hO : IsPureOrderIdeal O s) :
    (O.filter fun m => monomialDegree m = 0).card = 1 := by
  obtain ⟨⟨m₀, hm₀⟩, hdown, _⟩ := hO
  have h0 : (0 : Fin d → ℕ) ∈ O := hdown m₀ hm₀ 0 (fun _ => Nat.zero_le _)
  have heq : (O.filter fun m => monomialDegree m = 0) = {0} := by
    ext m
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨_, hdeg⟩
      funext j
      have hsum : ∑ i : Fin d, m i = 0 := hdeg
      exact (Finset.sum_eq_zero_iff.mp hsum) j (mem_univ j)
    · rintro rfl
      exact ⟨h0, by simp [monomialDegree]⟩
  rw [heq, card_singleton]

/-- Every finite matroid has $f_0(M) = 1$ (only the empty set is independent of size $0$). -/
@[category API, AMS 5]
lemma fVector_zero {E : Type*} [Fintype E] [DecidableEq E] (M : Matroid E) :
    fVector M 0 = 1 := by
  classical
  unfold fVector
  have heq : (Finset.univ.filter fun I : Finset E => M.Indep (I : Set E) ∧ I.card = 0) = {∅} := by
    ext I
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Finset.card_eq_zero]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨by simp, rfl⟩
  rw [heq, card_singleton]

/-- Every finite matroid has $h_0(M) = 1$. -/
@[category API, AMS 5]
lemma hVector_zero {E : Type*} [Fintype E] [DecidableEq E] (M : Matroid E) :
    hVector M 0 = 1 := by
  simp [hVector, fVector_zero]

/-- The singleton `{0}` is a pure order ideal of degree $0$ in $0$ variables. -/
@[category API, AMS 5]
lemma isPureOrderIdeal_zero :
    IsPureOrderIdeal ({(0 : Fin 0 → ℕ)} : Finset (Fin 0 → ℕ)) 0 := by
  refine ⟨⟨0, mem_singleton_self _⟩, ?_, ?_⟩
  · intro m hm m' _
    rw [mem_singleton] at hm ⊢
    exact Subsingleton.elim m' 0
  · intro m hm _
    rw [mem_singleton] at hm
    subst hm
    simp [monomialDegree]

/-- Stanley's conjecture holds for every finite matroid of rank $0$. -/
@[category test, AMS 5]
theorem stanley_matroid_hvector_conjecture.variants.rank_zero
    (n : ℕ) (M : Matroid (Fin n)) (hr : M.eRank.toNat = 0) :
    ∃ (d s : ℕ) (O : Finset (Fin d → ℕ)),
      IsPureOrderIdeal O s ∧ s ≤ M.eRank.toNat ∧
      ∀ k ≤ M.eRank.toNat, hVector M k = ((O.filter fun m => monomialDegree m = k).card : ℤ) := by
  refine ⟨0, 0, {0}, isPureOrderIdeal_zero, Nat.zero_le _, ?_⟩
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  rw [hVector_zero, isPureOrderIdeal_card_degree_zero isPureOrderIdeal_zero]
  rfl

/-- Stanley's conjecture holds for every finite matroid of rank $1$. -/
@[category test, AMS 5]
theorem stanley_matroid_hvector_conjecture.variants.rank_one
    (n : ℕ) (M : Matroid (Fin n)) (hr : M.eRank.toNat = 1) :
    ∃ (d s : ℕ) (O : Finset (Fin d → ℕ)),
      IsPureOrderIdeal O s ∧ s ≤ M.eRank.toNat ∧
      ∀ k ≤ M.eRank.toNat, hVector M k = ((O.filter fun m => monomialDegree m = k).card : ℤ) := by
  have hf1_pos : 1 ≤ fVector M 1 := by
    classical
    obtain ⟨B, hB⟩ := M.exists_isBase
    have htop : M.eRank ≠ ⊤ := by
      rw [← hB.encard_eq_eRank]
      exact (Set.toFinite B).encard_lt_top.ne
    have hBcard : B.encard = 1 := by
      rw [hB.encard_eq_eRank, ← ENat.natCast_toNat htop, hr]
      rfl
    obtain ⟨e, he⟩ := Set.encard_eq_one.mp hBcard
    have hmem : ({e} : Finset (Fin n)) ∈
        Finset.univ.filter fun I : Finset (Fin n) => M.Indep (I : Set (Fin n)) ∧ I.card = 1 := by
      simp only [mem_filter, mem_univ, true_and, card_singleton, and_true]
      simpa [he] using hB.indep
    exact Finset.card_pos.mpr ⟨{e}, hmem⟩
  have hh1 : hVector M 1 = (fVector M 1 : ℤ) - 1 := by
    simp [hVector, Finset.sum_range_succ, hr, fVector_zero]
    ring
  set m : ℕ := fVector M 1 - 1
  have hm_eq : (m : ℤ) = (fVector M 1 : ℤ) - 1 := by omega
  by_cases hm0 : m = 0
  · refine ⟨0, 0, {0}, isPureOrderIdeal_zero, by omega, ?_⟩
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · rw [hVector_zero, isPureOrderIdeal_card_degree_zero isPureOrderIdeal_zero]; rfl
    · rw [hh1, ← hm_eq, hm0]
      simp [monomialDegree]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    let O : Finset (Fin m → ℕ) :=
      insert 0 (Finset.univ.image fun j : Fin m => Pi.single j 1)
    have hdeg_single : ∀ j : Fin m, monomialDegree (Pi.single j (1 : ℕ)) = 1 := by
      intro j
      simp [monomialDegree, Pi.single_apply]
    have hO_pure : IsPureOrderIdeal O 1 := by
      refine ⟨⟨0, mem_insert_self _ _⟩, ?_, ?_⟩
      · intro x hx y hyx
        rcases mem_insert.mp hx with rfl | hx'
        · have hy0 : y = 0 := funext fun j => Nat.le_zero.mp (hyx j)
          rw [hy0]; exact mem_insert_self _ _
        · obtain ⟨j, _, rfl⟩ := mem_image.mp hx'
          by_cases hyj : y j = 0
          · have hy0 : y = 0 := by
              funext i
              by_cases hij : i = j
              · subst hij; exact hyj
              · have := hyx i
                simp [hij] at this
                exact this
            rw [hy0]; exact mem_insert_self _ _
          · have hy1 : y = Pi.single j 1 := by
              funext i
              by_cases hij : i = j
              · subst hij
                have := hyx i
                simp at this ⊢
                omega
              · have := hyx i
                simp [hij] at this
                simp [hij]
                omega
            rw [hy1]
            exact mem_insert_of_mem (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
      · intro x hx hmax
        rcases mem_insert.mp hx with rfl | hx'
        · exfalso
          let j₀ : Fin m := ⟨0, hm_pos⟩
          have hj₀ : Pi.single j₀ (1 : ℕ) ∈ O :=
            mem_insert_of_mem (mem_image.mpr ⟨j₀, mem_univ j₀, rfl⟩)
          have h0le : (0 : Fin m → ℕ) ≤ Pi.single j₀ 1 := fun _ => Nat.zero_le _
          have heq := hmax _ hj₀ h0le
          have hval := congrFun heq j₀
          simp at hval
        · obtain ⟨j, _, rfl⟩ := mem_image.mp hx'
          exact hdeg_single j
    refine ⟨m, 1, O, hO_pure, by omega, ?_⟩
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · rw [hVector_zero, isPureOrderIdeal_card_degree_zero hO_pure]; rfl
    · rw [hh1, ← hm_eq]
      have hfilt : (O.filter fun x => monomialDegree x = 1) =
          Finset.univ.image (fun j : Fin m => Pi.single j 1) := by
        ext x
        simp only [O, mem_filter, mem_insert, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨rfl | ⟨j, rfl⟩, hdeg⟩
          · simp [monomialDegree] at hdeg
          · exact ⟨j, rfl⟩
        · rintro ⟨j, rfl⟩
          exact ⟨Or.inr ⟨j, rfl⟩, hdeg_single j⟩
      rw [hfilt, Finset.card_image_of_injective _ (fun j₁ j₂ h => by
        by_contra hne
        have := congrFun h j₁
        simp [hne] at this), Finset.card_fin]

/-- Stanley's conjecture holds for the free (Boolean) matroid on `Fin n`, whose $h$-vector is
$(1, 0, \dots, 0)$. -/
@[category test, AMS 5]
theorem stanley_matroid_hvector_conjecture.variants.free (n : ℕ) :
    let M : Matroid (Fin n) := Matroid.freeOn Set.univ
    ∃ (d s : ℕ) (O : Finset (Fin d → ℕ)),
      IsPureOrderIdeal O s ∧ s ≤ M.eRank.toNat ∧
      ∀ k ≤ M.eRank.toNat, hVector M k = ((O.filter fun m => monomialDegree m = k).card : ℤ) := by
  intro M
  have hrank : M.eRank.toNat = n := by
    have hbase : M.IsBase Set.univ := by
      simp [M]
    have he : M.eRank = (n : ℕ∞) := by
      rw [← hbase.encard_eq_eRank, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rw [he]
    simp
  have hf : ∀ i, fVector M i = n.choose i := by
    intro i
    classical
    unfold fVector
    have heq : (Finset.univ.filter fun I : Finset (Fin n) => M.Indep (I : Set (Fin n)) ∧ I.card = i) =
        Finset.powersetCard i (Finset.univ : Finset (Fin n)) := by
      ext I
      simp [M, Matroid.freeOn_indep_iff]
    rw [heq, Finset.card_powersetCard, Finset.card_fin]
  refine ⟨0, 0, {0}, isPureOrderIdeal_zero, Nat.zero_le _, ?_⟩
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [hVector_zero, isPureOrderIdeal_card_degree_zero isPureOrderIdeal_zero]; rfl
  · have hdeg0 : (({(0 : Fin 0 → ℕ)} : Finset (Fin 0 → ℕ)).filter
        fun m => monomialDegree m = k).card = 0 := by
      have : (({(0 : Fin 0 → ℕ)} : Finset (Fin 0 → ℕ)).filter
          fun m => monomialDegree m = k) = ∅ := by
        ext m
        simp [monomialDegree, Nat.ne_of_lt hkpos]
      rw [this, card_empty]
    rw [hdeg0, Nat.cast_zero]
    unfold hVector
    rw [hrank]
    have hkn : k ≤ n := hrank ▸ hk
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - i) * ((n - i).choose (k - i) : ℤ) * (fVector M i : ℤ) =
          (n.choose k : ℤ) * ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hf i]
      have hid : n.choose i * (n - i).choose (k - i) = n.choose k * k.choose i := by
        have h1 := Nat.choose_mul (n := n) (k := k) (s := i) (by omega)
        linarith
      have hidZ : ((n - i).choose (k - i) : ℤ) * (n.choose i : ℤ) =
          (n.choose k : ℤ) * (k.choose i : ℤ) := by
        exact_mod_cast (mul_comm _ _).trans hid
      calc (-1 : ℤ) ^ (k - i) * ((n - i).choose (k - i) : ℤ) * (n.choose i : ℤ)
          = (-1 : ℤ) ^ (k - i) * (((n - i).choose (k - i) : ℤ) * (n.choose i : ℤ)) := by ring
        _ = (-1 : ℤ) ^ (k - i) * ((n.choose k : ℤ) * (k.choose i : ℤ)) := by rw [hidZ]
        _ = (n.choose k : ℤ) * ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have halt : ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) = 0 := by
      have hbin := add_pow (1 : ℤ) (-1 : ℤ) k
      simp only [add_neg_cancel, zero_pow (Nat.ne_of_gt hkpos), one_pow, one_mul] at hbin
      exact hbin.symm
    rw [halt, mul_zero]

end StanleyMatroidHVectorConjecture
