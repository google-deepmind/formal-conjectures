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
# Problem 2.6

by V. G. Vilyatser

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 2.6 (2nd Issue, 1967;
  21st ed., 2026).
- B. I. Plotkin, *Radical and nil-elements in groups* (*Радикал и нильэлементы в группах*),
  Izv. Vyssh. Uchebn. Zaved. Mat., 1958, no. 1(2), 130–135
  ([Math-Net.Ru](https://www.mathnet.ru/eng/ivm2879)).
- B. I. Plotkin, *Generalized solvable and generalized nilpotent groups* (*Обобщенные разрешимые
  и обобщенные нильпотентные группы*), Uspekhi Mat. Nauk, 13:4(82) (1958), 89–172
  ([Math-Net.Ru](https://www.mathnet.ru/eng/rm7455)).
-/

@[expose] public section

open scoped commutatorElement

namespace Kourovka.«2.6»

/-- The left-normed iterated commutator $[x, {_n} y]$ in the Kourovka / Plotkin convention,
defined by $[x, {_0} y] = x$ and $[x, {_{n+1}} y] = [[x, {_n} y], y]$ where
$[a, b] = a^{-1} b^{-1} a b$. -/
def engelComm {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => x
  | n + 1 => (engelComm x y n)⁻¹ * y⁻¹ * engelComm x y n * y

/-- The set of nil-elements (left Engel elements) of a group $G$:
$$L(G) = \{ g \in G \mid \forall x \in G,\; \exists n \in \mathbb{N},\; [x, {_n} g] = 1 \}.$$
In Plotkin's terminology (*Izv. Vyssh. Uchebn. Zaved. Mat.* 1958, no. 1(2), p. 130), these are
called *nil-elements*. -/
def leftEngelSet (G : Type*) [Group G] : Set G :=
  { g : G | ∀ x : G, ∃ n : ℕ, engelComm x g n = 1 }

/-- The set of generalized central elements (right Engel elements) of a group $G$:
$$R(G) = \{ g \in G \mid \forall x \in G,\; \exists n \in \mathbb{N},\; [g, {_n} x] = 1 \}.$$
In Plotkin's terminology (*Uspekhi Mat. Nauk* 13:4(82), 1958, §14.2, p. 141), these are called
*generalized central elements*, coinciding with Baer's *right Engel elements*. -/
def rightEngelSet (G : Type*) [Group G] : Set G :=
  { g : G | ∀ x : G, ∃ n : ℕ, engelComm g x n = 1 }

/-- A group $G$ is locally nilpotent if every finitely generated subgroup of $G$ is nilpotent. -/
def IsLocallyNilpotent (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Group.IsNilpotent H

/-- The locally nilpotent radical (Hirsch–Plotkin radical) $\rho(G)$ of a group $G$, defined as
the join of all normal locally nilpotent subgroups of $G$. By the Hirsch–Plotkin theorem, this
join is itself a normal locally nilpotent subgroup, hence the unique largest one. -/
def hirschPlotkinRadical (G : Type*) [Group G] : Subgroup G :=
  sSup { H : Subgroup G | H.Normal ∧ IsLocallyNilpotent H }

/-- According to B. I. Plotkin (*Izv. Vyssh. Uchebn. Zaved. Mat.* 1958, no. 1(2), p. 130;
Kourovka Notebook Problem 2.5), a group $G$ is an $NR$-group if the set of its nil-elements
(left Engel elements) coincides with its locally nilpotent (Hirsch–Plotkin) radical. -/
def IsNRGroup (G : Type*) [Group G] : Prop :=
  leftEngelSet G = (hirschPlotkinRadical G : Set G)

/-- The nil-kernel $NL(G)$ of a group $G$ (Plotkin, *Uspekhi Mat. Nauk* 13:4(82), 1958, §14.1(4),
p. 140), defined as the join of all normal subgroups $H \trianglelefteq G$ on which every element
of $G$ induces a nil-automorphism (equivalently, $(H : \mathrm{Set}\, G) \subseteq R(G)$).
Plotkin shows that $NL(G) \subseteq R(G)$, that $NL(G)$ coincides with the intersection of all
maximal Engel subgroups of $G$, and that $R(G) = NL(G)$ if and only if $R(G)$ is a subgroup
of $G$. -/
def nilKernel (G : Type*) [Group G] : Subgroup G :=
  sSup { H : Subgroup G | H.Normal ∧ (H : Set G) ⊆ rightEngelSet G }

/--
In an $NR$-group, the set of generalized central elements coincides with the nil-kernel. Is the
converse true, that is, must a group be an $NR$-group if the set of generalized central elements
coincides with the nil-kernel?

Here, following B. I. Plotkin (*Izv. Vyssh. Uchebn. Zaved. Mat.* 1958, no. 1(2), p. 130; *Uspekhi
Mat. Nauk* 13:4(82), 1958, §14.1–14.2, pp. 140–142):
- a *nil-element* is a left Engel element ($g \in L(G)$),
- an *$NR$-group* is a group in which $L(G)$ equals the locally nilpotent (Hirsch–Plotkin)
  radical $\rho(G)$,
- a *generalized central element* is a right Engel element ($g \in R(G)$), and
- the *nil-kernel* $NL(G)$ is the join of all normal subgroups contained in $R(G)$ (equivalently,
  the intersection of all maximal Engel subgroups of $G$).

The Kourovka Notebook (21st ed., 2026) still lists Problem 2.6 as open. Note that in E. S.
Golod's non-nilpotent 3-generator Engel group (1964/1969), every element is both left and right
Engel so $R(G) = G = NL(G)$ while $G$ is not locally nilpotent and hence not an $NR$-group;
however, no resolution has been recorded in the Kourovka Notebook.
-/
@[category research open, question, AMS 20]
theorem kourovka_2_6 :
    ∀ (G : Type) [Group G],
      rightEngelSet G = (nilKernel G : Set G) → IsNRGroup G := by
  sorry

/-! ### Basic API for Engel commutators, the nil-kernel, and $NR$-groups -/

/-- Iterated commutators starting at $1$ remain $1$. -/
@[category API, AMS 20]
lemma engelComm_one_left {G : Type*} [Group G] (y : G) (n : ℕ) :
    engelComm (1 : G) y n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [engelComm, ih]

/-- Iterated commutators against $1$ vanish for $n \ge 1$. -/
@[category API, AMS 20]
lemma engelComm_one_right {G : Type*} [Group G] (x : G) {n : ℕ} (hn : 1 ≤ n) :
    engelComm x (1 : G) n = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => simp [engelComm]
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, engelComm, ih]
    simp

/-- Iterated commutators satisfy $[x, {_{m+n}} y] = [[x, {_m} y], {_n} y]$. -/
@[category API, AMS 20]
lemma engelComm_add {G : Type*} [Group G] (x y : G) (m n : ℕ) :
    engelComm x y (m + n) = engelComm (engelComm x y m) y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, engelComm, engelComm, ih]

/-- Group homomorphisms preserve iterated Engel commutators. -/
@[category API, AMS 20]
lemma map_engelComm {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) (n : ℕ) :
    f (engelComm x y n) = engelComm (f x) (f y) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [engelComm, ih]

/-- The $n$-th iterated commutator $[x, {_n} y]$ lies in the $n$-th term of the lower central
series. -/
@[category API, AMS 20]
lemma engelComm_mem_lowerCentralSeries {G : Type*} [Group G] (x y : G) (n : ℕ) :
    engelComm x y n ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) n := by
  induction n with
  | zero =>
    simp [engelComm, Subgroup.lowerCentralSeries]
  | succ n ih =>
    rw [engelComm, Subgroup.lowerCentralSeries]
    have hcomm :
        (engelComm x y n)⁻¹ * y⁻¹ * engelComm x y n * y = ⁅(engelComm x y n)⁻¹, y⁻¹⁆ := by
      simp [commutatorElement_def]
    rw [hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ ih) (Subgroup.mem_top _)

/-- The identity element belongs to the set of left Engel elements. -/
@[category API, AMS 20]
lemma one_mem_leftEngelSet (G : Type*) [Group G] : (1 : G) ∈ leftEngelSet G :=
  fun x => ⟨1, engelComm_one_right x le_rfl⟩

/-- The identity element belongs to the set of right Engel elements. -/
@[category API, AMS 20]
lemma one_mem_rightEngelSet (G : Type*) [Group G] : (1 : G) ∈ rightEngelSet G :=
  fun _ => ⟨0, rfl⟩

/-- The set of right Engel elements is closed under conjugation. -/
@[category API, AMS 20]
lemma conj_mem_rightEngelSet {G : Type*} [Group G] {g : G} (hg : g ∈ rightEngelSet G) (c : G) :
    c * g * c⁻¹ ∈ rightEngelSet G := by
  intro x
  obtain ⟨n, hn⟩ := hg (c⁻¹ * x * c)
  refine ⟨n, ?_⟩
  have hmap := map_engelComm (MulAut.conj c : G →* G) g (c⁻¹ * x * c) n
  have hcx : c * (c⁻¹ * x * c) * c⁻¹ = x := by group
  simpa [MulAut.conj_apply, hn, hcx] using hmap.symm

/-- If $N \trianglelefteq G$ is contained in $R(G)$, then multiplying any element of $R(G)$ by an
element of $N$ remains in $R(G)$. -/
@[category API, AMS 20]
lemma mul_mem_rightEngelSet_of_normal {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (hN : (N : Set G) ⊆ rightEngelSet G) {a b : G} (ha : a ∈ N) (hb : b ∈ rightEngelSet G) :
    a * b ∈ rightEngelSet G := by
  intro x
  obtain ⟨n, hn⟩ := hb x
  have ha1 : QuotientGroup.mk' N a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
  have hquot : QuotientGroup.mk' N (engelComm (a * b) x n) = 1 := by
    rw [map_engelComm, map_mul, ha1, one_mul, ← map_engelComm, hn, map_one]
  have hmemN : engelComm (a * b) x n ∈ N := (QuotientGroup.eq_one_iff _).mp hquot
  obtain ⟨m, hm⟩ := hN hmemN x
  exact ⟨n + m, by rw [engelComm_add, hm]⟩

/-- Every element of the nil-kernel $NL(G)$ is a generalized central (right Engel) element
(Plotkin, *Uspekhi Mat. Nauk* 13:4(82), 1958, p. 142). -/
@[category API, AMS 20]
lemma nilKernel_subset_rightEngelSet (G : Type*) [Group G] :
    (nilKernel G : Set G) ⊆ rightEngelSet G := by
  let K : Set (Subgroup G) := { H : Subgroup G | H.Normal ∧ (H : Set G) ⊆ rightEngelSet G }
  have hne : K.Nonempty := ⟨⊥, inferInstance, fun x hx => by
    rw [SetLike.mem_coe, Subgroup.mem_bot] at hx
    exact hx ▸ one_mem_rightEngelSet G⟩
  have hdir : DirectedOn (· ≤ ·) K := by
    rintro H₁ ⟨hH₁n, hH₁R⟩ H₂ ⟨hH₂n, hH₂R⟩
    have : H₁.Normal := hH₁n
    have : H₂.Normal := hH₂n
    refine ⟨H₁ ⊔ H₂, ⟨inferInstance, ?_⟩, le_sup_left, le_sup_right⟩
    intro z hz
    rw [SetLike.mem_coe, Subgroup.mem_sup_of_normal_left] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    exact mul_mem_rightEngelSet_of_normal hH₁R ha (hH₂R hb)
  intro g hg
  rw [SetLike.mem_coe, nilKernel, Subgroup.mem_sSup_of_directedOn hne hdir] at hg
  obtain ⟨H, ⟨_, hHR⟩, hgH⟩ := hg
  exact hHR hgH

/-- The set of generalized central elements coincides with the nil-kernel if and only if
$R(G)$ is a subgroup of $G$ (Plotkin, *Uspekhi Mat. Nauk* 13:4(82), 1958, p. 142). -/
@[category API, AMS 20]
lemma rightEngelSet_eq_nilKernel_iff (G : Type*) [Group G] :
    rightEngelSet G = (nilKernel G : Set G) ↔ ∃ H : Subgroup G, (H : Set G) = rightEngelSet G := by
  constructor
  · intro h
    exact ⟨nilKernel G, h.symm⟩
  · rintro ⟨H, hH⟩
    have hHnorm : H.Normal := ⟨fun n hn g => by
      have hn' : n ∈ rightEngelSet G := hH ▸ hn
      have hconj := conj_mem_rightEngelSet hn' g
      have hmem : g * n * g⁻¹ ∈ (H : Set G) := hH.symm ▸ hconj
      exact hmem⟩
    have hHle : H ≤ nilKernel G := le_sSup ⟨hHnorm, hH.subset⟩
    exact Set.Subset.antisymm (hH ▸ hHle) (nilKernel_subset_rightEngelSet G)

/-- Every nilpotent group is locally nilpotent. -/
@[category API, AMS 20]
lemma isLocallyNilpotent_of_isNilpotent (G : Type*) [Group G] [Group.IsNilpotent G] :
    IsLocallyNilpotent G :=
  fun _ _ => inferInstance

/-- In any locally nilpotent group, the Hirsch–Plotkin radical is the whole group. -/
@[category API, AMS 20]
lemma hirschPlotkinRadical_eq_top_of_isLocallyNilpotent {G : Type*} [Group G]
    (hG : IsLocallyNilpotent G) : hirschPlotkinRadical G = ⊤ := by
  apply top_unique
  refine le_sSup ⟨inferInstance, ?_⟩
  intro H hH
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff H).mp hH
  have hmapFG : (H.map (⊤ : Subgroup G).subtype).FG := by
    rw [Subgroup.fg_iff]
    refine ⟨(⊤ : Subgroup G).subtype '' S, ?_, hSfin.image _⟩
    rw [← MonoidHom.map_closure, hS]
  have : Group.IsNilpotent (H.map (⊤ : Subgroup G).subtype) := hG _ hmapFG
  let e : H ≃* H.map (⊤ : Subgroup G).subtype :=
    H.equivMapOfInjective (⊤ : Subgroup G).subtype Subtype.val_injective
  refine Subgroup.isNilpotent_of_ker_le_center e.toMonoidHom ?_
  intro x hx
  have hx1 : x = 1 := e.injective (by simpa [MonoidHom.mem_ker] using hx)
  rw [hx1]
  exact Subgroup.one_mem _

/-- In any locally nilpotent group, every pair of elements satisfies the Engel condition. -/
@[category API, AMS 20]
lemma exists_engelComm_eq_one_of_isLocallyNilpotent {G : Type*} [Group G]
    (hG : IsLocallyNilpotent G) (x y : G) : ∃ n : ℕ, engelComm x y n = 1 := by
  let H : Subgroup G := Subgroup.closure {x, y}
  have hFG : H.FG := (Subgroup.fg_iff H).mpr ⟨{x, y}, rfl, Set.toFinite _⟩
  have hnil : Group.IsNilpotent H := hG H hFG
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil
  refine ⟨n, ?_⟩
  have hx : x ∈ H := Subgroup.subset_closure (by simp)
  have hy : y ∈ H := Subgroup.subset_closure (by simp)
  have hmem := engelComm_mem_lowerCentralSeries (⟨x, hx⟩ : H) ⟨y, hy⟩ n
  rw [hn, Subgroup.mem_bot] at hmem
  have hval := map_engelComm H.subtype ⟨x, hx⟩ ⟨y, hy⟩ n
  rw [hmem, map_one] at hval
  exact hval.symm

/-- Every locally nilpotent group is an $NR$-group and has $R(G) = NL(G) = G$. -/
@[category API, AMS 20]
lemma isNRGroup_of_isLocallyNilpotent {G : Type*} [Group G] (hG : IsLocallyNilpotent G) :
    IsNRGroup G ∧ rightEngelSet G = (nilKernel G : Set G) := by
  have hL : leftEngelSet G = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun g x => exists_engelComm_eq_one_of_isLocallyNilpotent hG x g
  have hR : rightEngelSet G = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun g x => exists_engelComm_eq_one_of_isLocallyNilpotent hG g x
  refine ⟨?_, ?_⟩
  · rw [IsNRGroup, hL, hirschPlotkinRadical_eq_top_of_isLocallyNilpotent hG, Subgroup.coe_top]
  · rw [rightEngelSet_eq_nilKernel_iff]
    exact ⟨⊤, by rw [Subgroup.coe_top, hR]⟩

/-- Every element of a normal locally nilpotent subgroup is a left Engel element (Plotkin,
*Izv. Vyssh. Uchebn. Zaved. Mat.* 1958, no. 1(2), p. 130). -/
@[category API, AMS 20]
lemma subset_leftEngelSet_of_normal_isLocallyNilpotent {G : Type*} [Group G]
    {H : Subgroup G} [H.Normal] (hH : IsLocallyNilpotent H) :
    (H : Set G) ⊆ leftEngelSet G := by
  intro g hg x
  have hcomm : engelComm x g 1 ∈ H := by
    have hconj : x⁻¹ * g⁻¹ * x ∈ H := by
      simpa [mul_assoc] using (inferInstance : H.Normal).conj_mem g⁻¹ (H.inv_mem hg) x⁻¹
    simpa [engelComm, mul_assoc] using H.mul_mem hconj hg
  obtain ⟨n, hn⟩ :=
    exists_engelComm_eq_one_of_isLocallyNilpotent hH ⟨engelComm x g 1, hcomm⟩ ⟨g, hg⟩
  refine ⟨1 + n, ?_⟩
  rw [engelComm_add]
  have hval := map_engelComm H.subtype ⟨engelComm x g 1, hcomm⟩ ⟨g, hg⟩ n
  rw [hn, map_one] at hval
  exact hval.symm

/-- If $[a, {_1} b] = [a, {_2} b]$ and $[a, {_1} b] \neq 1$, then $[a, {_n} b] \neq 1$ for every
$n \ge 1$. -/
@[category API, AMS 20]
lemma engelComm_ne_one_of_fixed {G : Type*} [Group G] {a b : G}
    (hfix : engelComm a b 1 = engelComm a b 2) (hne : engelComm a b 1 ≠ 1) :
    ∀ n : ℕ, engelComm a b (n + 1) ≠ 1 := by
  have heq1 : ∀ m : ℕ, engelComm a b (m + 1) = engelComm a b 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [engelComm, ih]
      exact hfix.symm
  intro n
  rw [heq1 n]
  exact hne

/-! ### Sanity tests -/

/-- Every abelian group is an $NR$-group and satisfies $R(G) = NL(G)$. -/
@[category test, AMS 20]
theorem commGroup_isNRGroup (G : Type*) [CommGroup G] :
    IsNRGroup G ∧ rightEngelSet G = (nilKernel G : Set G) :=
  isNRGroup_of_isLocallyNilpotent (isLocallyNilpotent_of_isNilpotent G)

/-- Every nilpotent group is an $NR$-group and satisfies $R(G) = NL(G)$. -/
@[category test, AMS 20]
theorem nilpotent_isNRGroup (G : Type*) [Group G] [Group.IsNilpotent G] :
    IsNRGroup G ∧ rightEngelSet G = (nilKernel G : Set G) :=
  isNRGroup_of_isLocallyNilpotent (isLocallyNilpotent_of_isNilpotent G)

/-- The rotation subgroup of the dihedral group $D_3 \cong S_3$. -/
def dihedral3Rotations : Subgroup (DihedralGroup 3) where
  carrier := { g | ∃ i : ZMod 3, g = DihedralGroup.r i }
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, rfl⟩
  one_mem' := ⟨0, rfl⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨-i, rfl⟩

/-- In $D_3 \cong S_3$, the right Engel set (generalized central elements) is trivial. -/
@[category test, AMS 20]
theorem dihedral3_rightEngelSet :
    rightEngelSet (DihedralGroup 3) = {1} := by
  ext g
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hg
    cases g with
    | r i =>
      fin_cases i
      · rfl
      · exfalso
        have hfix : engelComm (DihedralGroup.r (1 : ZMod 3)) (DihedralGroup.sr 0) 1 =
            engelComm (DihedralGroup.r (1 : ZMod 3)) (DihedralGroup.sr 0) 2 := by decide
        have hne : engelComm (DihedralGroup.r (1 : ZMod 3)) (DihedralGroup.sr 0) 1 ≠ 1 := by
          decide
        obtain ⟨n, hn⟩ := hg (DihedralGroup.sr 0)
        cases n with
        | zero => exact (by decide : DihedralGroup.r (1 : ZMod 3) ≠ 1) hn
        | succ k => exact engelComm_ne_one_of_fixed hfix hne k hn
      · exfalso
        have hfix : engelComm (DihedralGroup.r (2 : ZMod 3)) (DihedralGroup.sr 0) 1 =
            engelComm (DihedralGroup.r (2 : ZMod 3)) (DihedralGroup.sr 0) 2 := by decide
        have hne : engelComm (DihedralGroup.r (2 : ZMod 3)) (DihedralGroup.sr 0) 1 ≠ 1 := by
          decide
        obtain ⟨n, hn⟩ := hg (DihedralGroup.sr 0)
        cases n with
        | zero => exact (by decide : DihedralGroup.r (2 : ZMod 3) ≠ 1) hn
        | succ k => exact engelComm_ne_one_of_fixed hfix hne k hn
    | sr i =>
      exfalso
      have hbad : ∀ j : ZMod 3,
          engelComm (DihedralGroup.sr j) (DihedralGroup.sr (j + 1)) 1 =
            engelComm (DihedralGroup.sr j) (DihedralGroup.sr (j + 1)) 2 ∧
          engelComm (DihedralGroup.sr j) (DihedralGroup.sr (j + 1)) 1 ≠ 1 := by decide
      obtain ⟨hfix, hne⟩ := hbad i
      obtain ⟨n, hn⟩ := hg (DihedralGroup.sr (i + 1))
      cases n with
      | zero =>
        change DihedralGroup.sr i = DihedralGroup.r 0 at hn
        cases hn
      | succ k => exact engelComm_ne_one_of_fixed hfix hne k hn
  · rintro rfl
    exact one_mem_rightEngelSet _

/-- In $D_3 \cong S_3$, the nil-kernel is trivial and equals the set of right Engel elements. -/
@[category test, AMS 20]
theorem dihedral3_nilKernel :
    nilKernel (DihedralGroup 3) = ⊥ ∧
      rightEngelSet (DihedralGroup 3) = (nilKernel (DihedralGroup 3) : Set _) := by
  have hR : rightEngelSet (DihedralGroup 3) = ((⊥ : Subgroup (DihedralGroup 3)) : Set _) := by
    rw [dihedral3_rightEngelSet, Subgroup.coe_bot]
  have heq : rightEngelSet (DihedralGroup 3) = (nilKernel (DihedralGroup 3) : Set _) :=
    (rightEngelSet_eq_nilKernel_iff _).mpr ⟨⊥, hR.symm⟩
  refine ⟨?_, heq⟩
  ext g
  have hmem := Set.ext_iff.mp (hR.symm.trans heq) g
  exact hmem.symm

/-- In $D_3 \cong S_3$, the left Engel set equals the rotation subgroup of order $3$, strictly
larger than the right Engel set $\{1\}$. -/
@[category test, AMS 20]
theorem dihedral3_leftEngelSet :
    leftEngelSet (DihedralGroup 3) = (dihedral3Rotations : Set (DihedralGroup 3)) := by
  ext g
  constructor
  · intro hg
    cases g with
    | r i => exact ⟨i, rfl⟩
    | sr i =>
      exfalso
      have hbad : ∀ j : ZMod 3,
          engelComm (DihedralGroup.r (1 : ZMod 3)) (DihedralGroup.sr j) 1 =
            engelComm (DihedralGroup.r (1 : ZMod 3)) (DihedralGroup.sr j) 2 ∧
          engelComm (DihedralGroup.r (1 : ZMod 3)) (DihedralGroup.sr j) 1 ≠ 1 := by decide
      obtain ⟨hfix, hne⟩ := hbad i
      obtain ⟨n, hn⟩ := hg (DihedralGroup.r 1)
      cases n with
      | zero => exact (by decide : DihedralGroup.r (1 : ZMod 3) ≠ 1) hn
      | succ k => exact engelComm_ne_one_of_fixed hfix hne k hn
  · rintro ⟨i, rfl⟩ x
    refine ⟨2, ?_⟩
    cases x with
    | r j =>
      have h : ∀ a b : ZMod 3, engelComm (DihedralGroup.r a) (DihedralGroup.r b) 2 = 1 := by
        decide
      exact h j i
    | sr j =>
      have h : ∀ a b : ZMod 3, engelComm (DihedralGroup.sr a) (DihedralGroup.r b) 2 = 1 := by
        decide
      exact h j i

/-- $D_3 \cong S_3$ is a non-nilpotent finite $NR$-group whose Hirsch–Plotkin radical is the
rotation subgroup of order $3$. -/
@[category test, AMS 20]
theorem dihedral3_isNRGroup :
    hirschPlotkinRadical (DihedralGroup 3) = dihedral3Rotations ∧
      IsNRGroup (DihedralGroup 3) := by
  have hnorm : dihedral3Rotations.Normal := ⟨by
    rintro _ ⟨i, rfl⟩ c
    cases c with
    | r j => exact ⟨i, by simp [DihedralGroup.r_mul_r]⟩
    | sr j => exact ⟨-i, by simp [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]⟩⟩
  have hnil : Group.IsNilpotent dihedral3Rotations := by
    refine Subgroup.isNilpotent_of_ker_le_center (1 : dihedral3Rotations →* PUnit) ?_
    rintro ⟨_, i, rfl⟩ _
    rw [Subgroup.mem_center_iff]
    rintro ⟨_, j, rfl⟩
    ext
    simp [DihedralGroup.r_mul_r, add_comm]
  have hloc : IsLocallyNilpotent dihedral3Rotations :=
    @isLocallyNilpotent_of_isNilpotent _ _ hnil
  have hrad : hirschPlotkinRadical (DihedralGroup 3) = dihedral3Rotations := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro H ⟨hHn, hHloc⟩
      have : H.Normal := hHn
      have hsub := subset_leftEngelSet_of_normal_isLocallyNilpotent hHloc
      rw [dihedral3_leftEngelSet] at hsub
      exact hsub
    · exact le_sSup ⟨hnorm, hloc⟩
  exact ⟨hrad, by rw [IsNRGroup, dihedral3_leftEngelSet, hrad]⟩

end Kourovka.«2.6»
