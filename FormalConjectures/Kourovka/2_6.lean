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
- E. S. Golod, *Some problems of Burnside type*, Amer. Math. Soc. Transl. (2) 84 (1969), 83–88;
  see also A. Abdollahi, *Engel elements in groups*,
  [arXiv:1002.0309](https://arxiv.org/abs/1002.0309) (2010), §3.1.
- O. Khrulev, *A negative answer to Vilyatser's Problem 2.6 of the Kourovka Notebook*, preprint,
  [Zenodo 25737465](https://zenodo.org/records/25737465) (2026).
-/

@[expose] public section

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
p. 140; §14.2, p. 142), defined as the join of all normal subgroups $H \trianglelefteq G$ on which
every element of $G$ induces a nil-automorphism (equivalently, $(H : \mathrm{Set}\, G) \subseteq
R(G)$). Plotkin shows that $NL(G)$ is the largest normal subgroup contained in $R(G)$, so
$R(G) = NL(G)$ if and only if $R(G)$ is a subgroup of $G$. -/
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
- the *nil-kernel* $NL(G)$ is the join of all normal subgroups contained in $R(G)$ (the largest
  normal subgroup contained in $R(G)$).

The answer is negative: in E. S. Golod's finitely generated non-nilpotent Engel groups
(*Amer. Math. Soc. Transl.* (2) 84 (1969), 83–88; see also Abdollahi, arXiv:1002.0309, §3.1),
every element is both left and right Engel, so $R(G) = G = NL(G)$ while $G$ is not locally
nilpotent and hence $\rho(G) \ne G = L(G)$ (not an $NR$-group). See also O. Khrulev (2026),
Zenodo 25737465, for this deduction and further counterexamples; note that the 21st edition of the
Kourovka Notebook (2026) has not yet moved Problem 2.6 to its Archive of Solved Problems.
-/
@[category research solved, question, AMS 20]
theorem kourovka_2_6 :
    ¬ ∀ (G : Type) [Group G],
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
  induction k with
  | zero => simp [engelComm]
  | succ k _ => simp [engelComm]

/-- The identity element belongs to the set of left Engel elements. -/
@[category API, AMS 20]
lemma one_mem_leftEngelSet (G : Type*) [Group G] : (1 : G) ∈ leftEngelSet G :=
  fun x => ⟨1, engelComm_one_right x le_rfl⟩

/-- The identity element belongs to the set of right Engel elements. -/
@[category API, AMS 20]
lemma one_mem_rightEngelSet (G : Type*) [Group G] : (1 : G) ∈ rightEngelSet G :=
  fun _ => ⟨0, rfl⟩

/-- Every element of the nil-kernel $NL(G)$ is a generalized central (right Engel) element
(Plotkin, *Uspekhi Mat. Nauk* 13:4(82), 1958, p. 142). -/
@[category API, AMS 20]
lemma nilKernel_subset_rightEngelSet (G : Type*) [Group G] :
    (nilKernel G : Set G) ⊆ rightEngelSet G := by
  sorry

/-- The set of generalized central elements coincides with the nil-kernel if and only if
$R(G)$ is a subgroup of $G$ (Plotkin, *Uspekhi Mat. Nauk* 13:4(82), 1958, p. 142). -/
@[category API, AMS 20]
lemma rightEngelSet_eq_nilKernel_iff (G : Type*) [Group G] :
    rightEngelSet G = (nilKernel G : Set G) ↔ ∃ H : Subgroup G, (H : Set G) = rightEngelSet G := by
  sorry

/-- Every nilpotent group is locally nilpotent. -/
@[category API, AMS 20]
lemma isLocallyNilpotent_of_isNilpotent (G : Type*) [Group G] [Group.IsNilpotent G] :
    IsLocallyNilpotent G :=
  fun _ _ => inferInstance

/-- Every locally nilpotent group is an $NR$-group and has $R(G) = NL(G) = G$. -/
@[category API, AMS 20]
lemma isNRGroup_of_isLocallyNilpotent {G : Type*} [Group G] (hG : IsLocallyNilpotent G) :
    IsNRGroup G ∧ rightEngelSet G = (nilKernel G : Set G) := by
  sorry

/-- Every element of a normal locally nilpotent subgroup is a left Engel element (Plotkin,
*Izv. Vyssh. Uchebn. Zaved. Mat.* 1958, no. 1(2), p. 130). -/
@[category API, AMS 20]
lemma subset_leftEngelSet_of_normal_isLocallyNilpotent {G : Type*} [Group G]
    {H : Subgroup G} [H.Normal] (hH : IsLocallyNilpotent H) :
    (H : Set G) ⊆ leftEngelSet G := by
  sorry

/-- If $[a, {_1} b] = [a, {_2} b]$ and $[a, {_1} b] \neq 1$, then $[a, {_n} b] \neq 1$ for every
$n \ge 1$. -/
@[category API, AMS 20]
lemma engelComm_ne_one_of_fixed {G : Type*} [Group G] {a b : G}
    (hfix : engelComm a b 1 = engelComm a b 2) (hne : engelComm a b 1 ≠ 1) (n : ℕ) :
    engelComm a b (n + 1) ≠ 1 := by
  suffices ∀ m, engelComm a b (m + 1) = engelComm a b 1 by rwa [this n]
  intro m; induction m with
  | zero => rfl
  | succ m ih => rw [engelComm, ih, ← engelComm, ← hfix]

/-! ### Sanity tests -/

/-- Every abelian group is an $NR$-group and satisfies $R(G) = NL(G)$. -/
@[category test, AMS 20]
theorem commGroup_isNRGroup (G : Type*) [CommGroup G] :
    IsNRGroup G ∧ rightEngelSet G = (nilKernel G : Set G) := by
  have hcomm : ∀ x y : G, engelComm x y 1 = 1 := fun x y => by simp [engelComm]
  have hL : leftEngelSet G = Set.univ := Set.eq_univ_iff_forall.mpr fun g x => ⟨1, hcomm x g⟩
  have hR : rightEngelSet G = Set.univ := Set.eq_univ_iff_forall.mpr fun g x => ⟨1, hcomm g x⟩
  have hrad : hirschPlotkinRadical G = ⊤ :=
    top_unique <| le_sSup ⟨inferInstance, fun _ _ => inferInstance⟩
  have hnk : nilKernel G = ⊤ := top_unique <| le_sSup ⟨inferInstance, by simp [hR]⟩
  exact ⟨by rw [IsNRGroup, hL, hrad, Subgroup.coe_top], by rw [hR, hnk, Subgroup.coe_top]⟩

/-- Every nilpotent group is an $NR$-group and satisfies $R(G) = NL(G)$. -/
@[category test, AMS 20]
theorem nilpotent_isNRGroup (G : Type*) [Group G] [Group.IsNilpotent G] :
    IsNRGroup G ∧ rightEngelSet G = (nilKernel G : Set G) :=
  isNRGroup_of_isLocallyNilpotent (isLocallyNilpotent_of_isNilpotent G)

/-- The rotation subgroup of the dihedral group $D_3 \cong S_3$. -/
def dihedral3Rotations : Subgroup (DihedralGroup 3) where
  carrier := { g | ∃ i : ZMod 3, g = DihedralGroup.r i }
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
  one_mem' := ⟨0, rfl⟩
  inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩

/-- In $D_3 \cong S_3$, the right Engel set (generalized central elements) is trivial. -/
@[category test, AMS 20]
theorem dihedral3_rightEngelSet :
    rightEngelSet (DihedralGroup 3) = {1} := by
  ext g
  refine ⟨fun hg => by_contra fun hne1 => ?_, fun h => h ▸ one_mem_rightEngelSet _⟩
  have hbad : ∀ a : DihedralGroup 3, a ≠ 1 → ∃ x : DihedralGroup 3,
      engelComm a x 1 = engelComm a x 2 ∧ engelComm a x 1 ≠ 1 := by decide
  obtain ⟨x, hfix, hne⟩ := hbad g hne1
  obtain ⟨_ | k, hn⟩ := hg x
  · exact hne1 hn
  · exact engelComm_ne_one_of_fixed hfix hne k hn

/-- In $D_3 \cong S_3$, the nil-kernel is trivial and equals the set of right Engel elements. -/
@[category test, AMS 20]
theorem dihedral3_nilKernel :
    nilKernel (DihedralGroup 3) = ⊥ ∧
      rightEngelSet (DihedralGroup 3) = (nilKernel (DihedralGroup 3) : Set _) := by
  have hnk : nilKernel (DihedralGroup 3) = ⊥ :=
    bot_unique <| sSup_le fun H ⟨_, hH⟩ g hg => by
      simpa [dihedral3_rightEngelSet] using hH hg
  exact ⟨hnk, by rw [dihedral3_rightEngelSet, hnk, Subgroup.coe_bot]⟩

/-- In $D_3 \cong S_3$, the left Engel set equals the rotation subgroup of order $3$, strictly
larger than the right Engel set $\{1\}$. -/
@[category test, AMS 20]
theorem dihedral3_leftEngelSet :
    leftEngelSet (DihedralGroup 3) = (dihedral3Rotations : Set (DihedralGroup 3)) := by
  ext g
  refine ⟨fun hg => ?_, fun ⟨i, hi⟩ x => hi ▸ ⟨2, ?_⟩⟩
  · rcases g with i | i
    · exact ⟨i, rfl⟩
    · have hbad : ∀ j : ZMod 3, engelComm (DihedralGroup.r 1) (DihedralGroup.sr j) 1 =
          engelComm (DihedralGroup.r 1) (DihedralGroup.sr j) 2 ∧
          engelComm (DihedralGroup.r 1) (DihedralGroup.sr j) 1 ≠ 1 := by decide
      obtain ⟨_ | k, hn⟩ := hg (DihedralGroup.r 1)
      · exact absurd hn (by decide : DihedralGroup.r (1 : ZMod 3) ≠ 1)
      · exact absurd hn (engelComm_ne_one_of_fixed (hbad i).1 (hbad i).2 k)
  · exact (by decide : ∀ (x : DihedralGroup 3) (b : ZMod 3),
      engelComm x (DihedralGroup.r b) 2 = 1) x i

/-- $D_3 \cong S_3$ is a non-nilpotent finite $NR$-group whose Hirsch–Plotkin radical is the
rotation subgroup of order $3$. -/
@[category test, AMS 20]
theorem dihedral3_isNRGroup :
    hirschPlotkinRadical (DihedralGroup 3) = dihedral3Rotations ∧
      IsNRGroup (DihedralGroup 3) := by
  have hnorm : dihedral3Rotations.Normal := ⟨by
    rintro _ ⟨i, rfl⟩ (_ | _)
    · exact ⟨i, by simp [DihedralGroup.r_mul_r]⟩
    · exact ⟨-i, by simp [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]⟩⟩
  have hnil : Group.IsNilpotent dihedral3Rotations :=
    Subgroup.isNilpotent_of_ker_le_center (1 : dihedral3Rotations →* PUnit) fun ⟨_, i, hi⟩ _ =>
      Subgroup.mem_center_iff.mpr fun ⟨_, j, hj⟩ => by
        subst hi hj; ext; simp [DihedralGroup.r_mul_r, add_comm]
  have hrad : hirschPlotkinRadical (DihedralGroup 3) = dihedral3Rotations :=
    le_antisymm (sSup_le fun H ⟨hHn, hHloc⟩ => by
      have := hHn; simpa [dihedral3_leftEngelSet] using
        subset_leftEngelSet_of_normal_isLocallyNilpotent hHloc)
      (le_sSup ⟨hnorm, @isLocallyNilpotent_of_isNilpotent _ _ hnil⟩)
  exact ⟨hrad, by rw [IsNRGroup, dihedral3_leftEngelSet, hrad]⟩

end Kourovka.«2.6»
