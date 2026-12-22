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
# Segre's MDS conjecture (1955)

A linear $[n, k, d]_q$ code over a finite field $\mathbb{F}_q$ is called **maximum distance
separable (MDS)** if its minimum Hamming distance attains the Singleton bound $d = n - k + 1$.
Equivalently, the columns of a generator matrix form an $n$-arc in the projective space
$\mathrm{PG}(k - 1, q)$.

In 1955, Beniamino Segre conjectured that for any linear $[n, k]_q$ MDS code with
$2 \le k \le q$, the length satisfies $n \le q + 1$, except when $q$ is even and
$k \in \{3, q - 1\}$, in which case $n \le q + 2$ (attained by hyperovals in $\mathrm{PG}(2, q)$
and their duals). Simeon Ball (2012) proved the conjecture whenever $q$ is prime, while the
general case for non-prime prime powers $q = p^m$ ($m \ge 2$) remains open.

*References:*
* [Se55] Segre, B. (1955). "Curve razionali normali e $k$-archi negli spazi finiti."
  *Ann. Mat. Pura Appl.* (4) 39, pp. 357–379.
* [MS77] MacWilliams, F. J. and Sloane, N. J. A. (1977). *The Theory of Error-Correcting Codes*.
  North-Holland, Chapter 11, Research Problem 11.1.
* [Ba12] Ball, S. (2012). "On sets of vectors of a finite vector space in which every subset of
  basis size is a basis." *J. Eur. Math. Soc.* 14(3), pp. 733–748.
  [arXiv:1103.5973](https://arxiv.org/abs/1103.5973)
-/

@[expose] public section

open Finset

namespace MDSConjecture

/-- The Hamming weight of a vector `v : Fin n → F`: the number of nonzero coordinates. -/
def hammingWeight {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

/-- A linear code `C ≤ (Fin n → F)` is maximum distance separable (MDS) if every nonzero
codeword has Hamming weight at least `n - dim(C) + 1`, attaining the Singleton bound. -/
def IsLinearMDSCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ c ∈ C, c ≠ 0 → n - Module.finrank F C + 1 ≤ hammingWeight c

/--
**Segre's MDS conjecture (1955).**

Let $F$ be a finite field of order $q$, and let $C \le F^n$ be a linear MDS code of dimension
$k$ with $2 \le k \le q$. Then $n \le q + 1$, unless $q$ is even and $k \in \{3, q - 1\}$,
in which case $n \le q + 2$ [Se55, MS77, Ba12].
-/
@[category research open, AMS 5 51 94]
theorem mds_conjecture :
    ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
      (n : ℕ) (C : Submodule F (Fin n → F)),
      IsLinearMDSCode C →
      2 ≤ Module.finrank F C →
      Module.finrank F C ≤ Fintype.card F →
      n ≤ if Even (Fintype.card F) ∧
            (Module.finrank F C = 3 ∨ Module.finrank F C = Fintype.card F - 1)
          then Fintype.card F + 2
          else Fintype.card F + 1 := by
  sorry

/-- **Singleton bound:** every linear code `C ≤ F^n` of dimension `k ≥ 1` contains a nonzero
codeword of Hamming weight at most `n - k + 1`. -/
@[category API, AMS 5 94]
theorem singleton_bound {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (hk : 1 ≤ Module.finrank F C) :
    ∃ c ∈ C, c ≠ 0 ∧ hammingWeight c ≤ n - Module.finrank F C + 1 := by
  set k := Module.finrank F C with hk_def
  have hkn : k ≤ n := by
    have h1 : Module.finrank F C ≤ Module.finrank F (Fin n → F) := Submodule.finrank_le C
    simpa [Module.finrank_pi] using h1
  let proj : C →ₗ[F] (Fin (k - 1) → F) :=
    { toFun := fun v j => v.1 ⟨j.1, by omega⟩
      map_add' := fun u v => rfl
      map_smul' := fun a v => rfl }
  have hker_pos : 0 < Module.finrank F (LinearMap.ker proj) := by
    have hrr := LinearMap.finrank_range_add_finrank_ker proj
    have hrange : Module.finrank F (LinearMap.range proj) ≤ k - 1 := by
      have h1 := Submodule.finrank_le (LinearMap.range proj)
      simpa [Module.finrank_pi] using h1
    omega
  have hker_ne : LinearMap.ker proj ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨v.1, v.2, fun h0 => hv_ne (Subtype.ext h0), ?_⟩
  have hsub : Finset.univ.filter (fun i : Fin n => v.1 i ≠ 0) ⊆
      Finset.univ.filter (fun i : Fin n => k - 1 ≤ i.1) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    by_contra hlt
    push Not at hlt
    have hproj : proj v ⟨i.1, hlt⟩ = 0 := by
      have := LinearMap.mem_ker.mp hv_ker
      simp [this]
    exact hi hproj
  have hcard : (Finset.univ.filter (fun i : Fin n => k - 1 ≤ i.1)).card = n - k + 1 := by
    have hcompl : (Finset.univ.filter (fun i : Fin n => i.1 < k - 1)).card = k - 1 := by
      have hbij : (Finset.univ.filter (fun i : Fin n => i.1 < k - 1)).card =
          (Finset.univ : Finset (Fin (k - 1))).card := by
        refine Finset.card_bij (fun i hi => ⟨i.1, (mem_filter.mp hi).2⟩) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨⟨j.1, by omega⟩, by simp, by ext; rfl⟩
      simpa using hbij
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => i.1 < k - 1)
    have heq : Finset.univ.filter (fun i : Fin n => ¬ i.1 < k - 1) =
        Finset.univ.filter (fun i : Fin n => k - 1 ≤ i.1) := by
      ext i; simp [not_lt]
    rw [heq, hcompl, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  calc hammingWeight v.1
      ≤ (Finset.univ.filter (fun i : Fin n => k - 1 ≤ i.1)).card := Finset.card_le_card hsub
    _ = n - k + 1 := hcard

/-- **The `k = 2` case of the MDS conjecture:** every linear MDS code of dimension `2` over a
finite field `F` has length at most `|F| + 1`. -/
@[category test, AMS 5 51 94]
theorem mds_conjecture_dim_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) (hMDS : IsLinearMDSCode C)
    (hk : Module.finrank F C = 2) :
    n ≤ Fintype.card F + 1 := by
  classical
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let K : Fin n → Submodule F C := fun i =>
    LinearMap.ker
      ({ toFun := fun v : C => v.1 i
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : C →ₗ[F] F)
  let S : Fin n → Finset C := fun i =>
    (Finset.univ : Finset C).filter (fun v => v ∈ K i ∧ v ≠ 0)
  have hS_card : ∀ i : Fin n, q - 1 ≤ (S i).card := by
    intro i
    let eval_i : C →ₗ[F] F :=
      { toFun := fun v : C => v.1 i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrr := LinearMap.finrank_range_add_finrank_ker eval_i
    have hrange : Module.finrank F (LinearMap.range eval_i) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range eval_i)
      simpa using this
    have hker_dim : 1 ≤ Module.finrank F (K i) := by
      change 1 ≤ Module.finrank F (LinearMap.ker eval_i)
      omega
    have hK_card : q ≤ Fintype.card (K i) := by
      have hcard := Module.card_eq_pow_finrank (K := F) (V := K i)
      rw [hcard]
      exact Nat.le_self_pow (by omega) q
    have hS_eq : (S i).card + 1 = Fintype.card (K i) := by
      have h0 : (0 : C) ∉ S i := by simp [S]
      have hbij : (insert (0 : C) (S i)).card = Fintype.card (K i) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun x hx => ⟨x, ?_⟩) ?_ ?_ ?_
        · rcases mem_insert.mp hx with rfl | hxS
          · exact (K i).zero_mem
          · exact (mem_filter.mp hxS).2.1
        · intro _ _; exact mem_univ _
        · intro a _ b _ h; exact congrArg Subtype.val h
        · intro y _
          refine ⟨y.1, ?_, by ext; rfl⟩
          by_cases hy : y.1 = 0
          · rw [hy]; exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, y.2, hy⟩)
      rw [Finset.card_insert_of_notMem h0] at hbij
      exact hbij
    omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) S := by
    intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have hv0 : v.1 ≠ 0 := fun h => (mem_filter.mp hvi).2.2 (Subtype.ext h)
    have hvi0 : v.1 i = 0 := (mem_filter.mp hvi).2.1
    have hvj0 : v.1 j = 0 := (mem_filter.mp hvj).2.1
    have hwt_ge : n - 2 + 1 ≤ hammingWeight v.1 := by
      simpa [hk] using hMDS v.1 v.2 hv0
    have hsub : Finset.univ.filter (fun t : Fin n => v.1 t ≠ 0) ⊆
        (Finset.univ : Finset (Fin n)) \ {i, j} := by
      intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
      exact ⟨fun h => ht (h ▸ hvi0), fun h => ht (h ▸ hvj0)⟩
    have hwt_le : hammingWeight v.1 ≤ n - 2 := by
      calc hammingWeight v.1
          ≤ ((Finset.univ : Finset (Fin n)) \ {i, j}).card := Finset.card_le_card hsub
        _ = n - 2 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, Finset.card_pair hij]
    have hn2 : 2 ≤ n := by
      have h1 : Module.finrank F C ≤ Module.finrank F (Fin n → F) := Submodule.finrank_le C
      simpa [hk, Module.finrank_pi] using h1
    omega
  have hbiU_sub : Finset.univ.biUnion S ⊆ (Finset.univ : Finset C).erase 0 := by
    intro v hv
    simp only [mem_biUnion, mem_univ, true_and, S, mem_filter] at hv
    obtain ⟨_, _, hvne⟩ := hv
    exact mem_erase.mpr ⟨hvne, mem_univ _⟩
  have hC_card : Fintype.card C = q ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := C), hk]
  have hcount : n * (q - 1) ≤ q ^ 2 - 1 := by
    calc n * (q - 1)
        = ∑ _i : Fin n, (q - 1) := by simp
      _ ≤ ∑ i : Fin n, (S i).card := Finset.sum_le_sum (fun i _ => hS_card i)
      _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion hdisj).symm
      _ ≤ ((Finset.univ : Finset C).erase 0).card := Finset.card_le_card hbiU_sub
      _ = q ^ 2 - 1 := by rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, hC_card]
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  rw [hfac] at hcount
  exact Nat.le_of_mul_le_mul_right hcount (by omega)

/-- **Necessity of `2 ≤ k`:** for every `n ≥ 1`, the repetition code has dimension `1` and is
MDS, so no length bound in terms of `|F|` holds when `k = 1`. -/
@[category test, AMS 5 94]
theorem mds_dim_one_unbounded {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : Submodule F (Fin n → F), Module.finrank F C = 1 ∧ IsLinearMDSCode C := by
  let v : Fin n → F := fun _ => 1
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hn⟩
    exact one_ne_zero this
  refine ⟨Submodule.span F {v}, finrank_span_singleton hv, ?_⟩
  intro c hc hc0
  rw [finrank_span_singleton hv]
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc
  have ha : a ≠ 0 := fun h => hc0 (by simp [h])
  have hwt : hammingWeight (a • v) = n := by
    simp [hammingWeight, v, ha]
  omega

/-- The full space `⊤ : Submodule F (Fin n → F)` is a linear MDS code of dimension `n`. -/
@[category test, AMS 5 94]
theorem mds_full_space {F : Type*} [Field F] [DecidableEq F] (n : ℕ) :
    Module.finrank F (⊤ : Submodule F (Fin n → F)) = n ∧
    IsLinearMDSCode (⊤ : Submodule F (Fin n → F)) := by
  have hdim : Module.finrank F (⊤ : Submodule F (Fin n → F)) = n := by
    simp
  refine ⟨hdim, ?_⟩
  intro c _ hc0
  rw [hdim, Nat.sub_self, Nat.zero_add]
  have ⟨i, hi⟩ : ∃ i : Fin n, c i ≠ 0 := by
    by_contra h
    push Not at h
    exact hc0 (funext h)
  exact Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

/-- **Parity-check code (sharpness at `k = q` and necessity of `k ≤ q`):** for every `k ≥ 1`,
the zero-sum hyperplane in `F^(k + 1)` is a linear MDS code of dimension `k` and length `k + 1`
(minimum distance `2`). -/
@[category test, AMS 5 94]
theorem mds_parity_check {F : Type*} [Field F] [DecidableEq F] (k : ℕ) :
    ∃ C : Submodule F (Fin (k + 1) → F), Module.finrank F C = k ∧ IsLinearMDSCode C := by
  let sumMap : (Fin (k + 1) → F) →ₗ[F] F :=
    { toFun := fun v => ∑ i, v i
      map_add' := fun u v => Finset.sum_add_distrib
      map_smul' := fun a v => by simp [Finset.mul_sum] }
  have hsurj : Function.Surjective sumMap := by
    intro a
    refine ⟨Pi.single 0 a, ?_⟩
    simp [sumMap]
  have hdim : Module.finrank F (LinearMap.ker sumMap) = k := by
    have hrr := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [LinearMap.range_eq_top.mpr hsurj] at hrr
    simp at hrr
    omega
  refine ⟨LinearMap.ker sumMap, hdim, ?_⟩
  intro c hc hc0
  rw [hdim]
  have hsum : ∑ i : Fin (k + 1), c i = 0 := LinearMap.mem_ker.mp hc
  have ⟨i, hi⟩ : ∃ i : Fin (k + 1), c i ≠ 0 := by
    by_contra h; push Not at h; exact hc0 (funext h)
  have ⟨j, hji, hj⟩ : ∃ j : Fin (k + 1), j ≠ i ∧ c j ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : ∑ t ∈ (Finset.univ : Finset (Fin (k + 1))).erase i, c t = 0 :=
      Finset.sum_eq_zero (fun t ht => h t (mem_erase.mp ht).1)
    rw [← Finset.add_sum_erase _ _ (mem_univ i), hzero, add_zero] at hsum
    exact hi hsum
  have hpair : ({i, j} : Finset (Fin (k + 1))) ⊆
      Finset.univ.filter (fun t => c t ≠ 0) := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [hi, hj]
  have h2 : 2 ≤ hammingWeight c := by
    calc 2 = ({i, j} : Finset (Fin (k + 1))).card := (Finset.card_pair hji.symm).symm
      _ ≤ hammingWeight c := Finset.card_le_card hpair
  omega

end MDSConjecture
