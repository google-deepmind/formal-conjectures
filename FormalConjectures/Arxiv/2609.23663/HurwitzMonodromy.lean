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
# Hurwitz Existence Problem (Zieve's Conjecture) and Monodromy Groups of Branched Coverings

Let $f : X \to \mathbb{P}^1(\mathbb{C})$ be a non-constant holomorphic map (branched covering) of
degree $n \ge 1$ from a connected compact Riemann surface $X$ of genus $g$ to the Riemann sphere.
By Riemann's existence theorem, such coverings are encoded combinatorially by finite branch-cycle
tuples $(\sigma_1, \dots, \sigma_r)$ in $S_n$ such that $\sigma_1 \cdots \sigma_r = 1$, the
monodromy group $G = \langle \sigma_1, \dots, \sigma_r \rangle \le S_n$ acts transitively on
$\{1, \dots, n\}$, and the Riemann–Hurwitz relation
$$\sum_{i=1}^r \operatorname{ind}(\sigma_i) = 2(n + g - 1)$$
holds, where $\operatorname{ind}(\sigma) = n - c(\sigma) = \sum (e - 1)$ is the ramification
index of $\sigma$ summed over its cycle lengths $e$.

This file formalizes two closely related problems on branch-cycle tuples and genus-$g$ monodromy
groups:

1. **Zieve's Conjecture on the Hurwitz Existence Problem** (open; communicated by M. E. Zieve in
   2019, recorded in Petronio 2020, and reduced to the three-branch-point case by Liu, Sun, Xu,
   Ye, and Zhou in [arXiv:2609.23663](https://arxiv.org/abs/2609.23663)):
   Given a candidate branch datum $\Lambda = (\lambda_1, \dots, \lambda_k)$ of nontrivial
   partitions of $d \ge 2$ satisfying the Riemann–Hurwitz relation for some source genus $h \ge 0$,
   if $\gcd(\lambda_i) = 1$ for every $i$ and the lcm condition
   $\sum_{i=1}^k (1 - 1 / \operatorname{lcm}(\lambda_i)) \ne 2$ holds, then $\Lambda$ is
   realizable by a transitive product-one tuple of permutations in $S_d$ with cycle types
   $\lambda_1, \dots, \lambda_k$. This conjecture remains open even for $k = 3$ branch points.

2. **Guralnick–Thompson Conjecture** (1990; proved by Frohardt and Magaard in 2001):
   For each fixed genus $g \ge 0$, only finitely many isomorphism classes of finite simple groups
   other than cyclic groups and alternating groups $A_k$ ($k \ge 5$) can occur as composition
   factors of a genus-$g$ monodromy group $G \le S_n$.

*References:*
- X. Liu, T. Sun, B. Xu, Y. Ye, and Y. Zhou, *Reduction of Zieve's Conjecture on the Hurwitz
  Existence Problem to Three Branch Points*,
  [arXiv:2609.23663](https://arxiv.org/abs/2609.23663).
- C. Petronio, *The Hurwitz existence problem for surface branched covers*,
  Winter Braids Lecture Notes **7** (2020), Exposé no. 2, 1–43,
  [doi:10.5802/wbln.34](https://doi.org/10.5802/wbln.34).
- [Wikipedia, *Riemann's existence
  theorem*](https://en.wikipedia.org/wiki/Riemann%27s_existence_theorem)
- [Wikipedia, *Riemann–Hurwitz
  formula*](https://en.wikipedia.org/wiki/Riemann%E2%80%93Hurwitz_formula)
- [R. M. Guralnick and J. G. Thompson, *Finite groups of genus zero*,
  J. Algebra **131** (1990), 303–341](https://doi.org/10.1016/0021-8693(90)90178-q)
- [M. Aschbacher, *On conjectures of Guralnick and Thompson*,
  J. Algebra **135** (1990), 277–343](https://doi.org/10.1016/0021-8693(90)90292-V)
- [D. Frohardt and K. Magaard, *Composition factors of monodromy groups*,
  Ann. of Math. **154** (2001), 327–345](https://doi.org/10.2307/3062099)
-/

@[expose] public section

namespace Arxiv.«2609.23663»

/-! ## Core definitions: monodromy groups, composition factors, and branch data -/

/-- The ramification index $\operatorname{ind}(\sigma) = \sum (e - 1)$ of a permutation
$\sigma \in S_n$, where the sum runs over the lengths $e \ge 2$ of the nontrivial disjoint cycles
of $\sigma$. Equivalently, $\operatorname{ind}(\sigma) = n - c(\sigma)$ where $c(\sigma)$ is the
number of orbits of $\langle \sigma \rangle$ on $\operatorname{Fin} n$. -/
noncomputable def permIndex {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (σ.cycleType.map (· - 1)).sum

/-- The full cycle-length partition of a permutation $\sigma \in S_d$, including a part $1$ for
each fixed point of $\sigma$. -/
noncomputable def fullCycleType {d : ℕ} (σ : Equiv.Perm (Fin d)) : Multiset ℕ :=
  σ.cycleType + Multiset.replicate (d - σ.support.card) 1

/-- The branching defect $b(\lambda) = d - \ell(\lambda)$ of a partition $\lambda \vdash d$,
matching the ramification index of any permutation in $S_d$ with full cycle partition $\lambda$. -/
def branchDefect {d : ℕ} (μ : Nat.Partition d) : ℕ :=
  d - μ.parts.card

/-- The greatest common divisor $g(\lambda)$ of the parts of a partition $\lambda \vdash d$. -/
def partitionGcd {d : ℕ} (μ : Nat.Partition d) : ℕ :=
  μ.parts.toFinset.gcd id

/-- The least common multiple $m(\lambda)$ of the parts of a partition $\lambda \vdash d$. -/
def partitionLcm {d : ℕ} (μ : Nat.Partition d) : ℕ :=
  μ.parts.toFinset.lcm id

/-- A partition $\lambda \vdash d$ is *nontrivial* if $\lambda \neq [1^d]$. -/
def IsNontrivialPartition {d : ℕ} (μ : Nat.Partition d) : Prop :=
  μ.parts ≠ Multiset.replicate d 1

/-- A finite branch datum $\Lambda = (\lambda_1, \dots, \lambda_k)$ of degree $d$ is a
*candidate datum* of source genus $h \ge 0$ if every partition $\lambda_i$ is nontrivial and the
Riemann–Hurwitz relation $\sum_{i=1}^k b(\lambda_i) = 2(d + h - 1)$ holds. -/
def IsCandidateDatum {d : ℕ} (h : ℕ) (Λ : List (Nat.Partition d)) : Prop :=
  (∀ μ ∈ Λ, IsNontrivialPartition μ) ∧
  (Λ.map branchDefect).sum = 2 * (d + h - 1)

/-- A candidate branch datum $\Lambda = (\lambda_1, \dots, \lambda_k)$ of degree $d$ and source
genus $h$ is *Zieve-admissible* if $\gcd(\lambda_i) = 1$ for every $i$ and it satisfies the lcm
condition $\sum_{i=1}^k (1 - 1 / \operatorname{lcm}(\lambda_i)) \neq 2$. -/
def IsZieveAdmissible {d : ℕ} (h : ℕ) (Λ : List (Nat.Partition d)) : Prop :=
  IsCandidateDatum h Λ ∧
  (∀ μ ∈ Λ, partitionGcd μ = 1) ∧
  (Λ.map fun μ => (1 : ℚ) - (partitionLcm μ : ℚ)⁻¹).sum ≠ 2

/-- A branch datum $\Lambda = (\lambda_1, \dots, \lambda_k)$ of degree $d$ is *realizable* over
the sphere $S^2$ if there exist permutations $\sigma_1, \dots, \sigma_k \in S_d$ with full cycle
partitions $\lambda_1, \dots, \lambda_k$ such that $\sigma_1 \cdots \sigma_k = 1$ and
$\langle \sigma_1, \dots, \sigma_k \rangle$ acts transitively on $\operatorname{Fin} d$. -/
def IsRealizableBranchDatum {d : ℕ} (Λ : List (Nat.Partition d)) : Prop :=
  ∃ l : List (Equiv.Perm (Fin d)),
    List.Forall₂ (fun σ μ => fullCycleType σ = μ.parts) l Λ ∧
    l.prod = 1 ∧
    MulAction.IsPretransitive (Subgroup.closure {σ | σ ∈ l}) (Fin d)

/-- A finite chain
$\bot = H_0 \trianglelefteq H_1 \trianglelefteq \cdots \trianglelefteq H_k = \top$
of subgroups of $G$ whose consecutive quotients $H_{i+1} / H_i$ are simple groups. -/
structure IsCompositionSeries {G : Type*} [Group G] (k : ℕ)
    (H : Fin (k + 1) → Subgroup G) : Prop where
  bot_eq : H 0 = ⊥
  top_eq : H (Fin.last k) = ⊤
  le_succ : ∀ i : Fin k, H i.castSucc ≤ H i.succ
  normal_succ : ∀ i : Fin k, ((H i.castSucc).subgroupOf (H i.succ)).Normal
  simple_quot : ∀ i : Fin k,
    have := normal_succ i
    IsSimpleGroup (H i.succ ⧸ (H i.castSucc).subgroupOf (H i.succ))

/-- A group $S$ is a composition factor of $G$ if it is isomorphic to one of the consecutive simple
quotients $H_{i+1} / H_i$ in a composition series of $G$. -/
def IsCompositionFactor (G S : Type*) [Group G] [Group S] : Prop :=
  ∃ (k : ℕ) (H : Fin (k + 1) → Subgroup G) (hH : IsCompositionSeries k H) (i : Fin k),
    have := hH.normal_succ i
    Nonempty (S ≃* (H i.succ ⧸ (H i.castSucc).subgroupOf (H i.succ)))

/-- A subgroup $G \le S_n$ is a *monodromy group of genus $g$* (by Riemann's existence theorem, the
monodromy group of a degree-$n$ branched cover $X \to \mathbb{P}^1(\mathbb{C})$ from a connected
compact Riemann surface $X$ of genus $g$) if $n \ge 1$ and there exists a finite branch-cycle list
$[\sigma_1, \dots, \sigma_r]$ in $S_n$ such that:
1. $G = \langle \sigma_1, \dots, \sigma_r \rangle$ acts transitively on $\operatorname{Fin} n$,
2. $\sigma_1 \sigma_2 \cdots \sigma_r = 1$, and
3. $\sum_{i=1}^r \operatorname{ind}(\sigma_i) = 2(n + g - 1)$ (Riemann–Hurwitz). -/
def IsGenusMonodromyGroup (g n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  0 < n ∧
  ∃ l : List (Equiv.Perm (Fin n)),
    Subgroup.closure {σ | σ ∈ l} = G ∧
    MulAction.IsPretransitive G (Fin n) ∧
    l.prod = 1 ∧
    (l.map permIndex).sum = 2 * (n + g - 1)

/-! ## API lemmas and unit tests -/

/-- The identity permutation has ramification index $0$. -/
@[category API, AMS 20]
theorem permIndex_one {n : ℕ} : permIndex (1 : Equiv.Perm (Fin n)) = 0 := by
  simp [permIndex, Equiv.Perm.cycleType_one]

/-- Inverses have the same ramification index. -/
@[category API, AMS 20]
theorem permIndex_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permIndex σ⁻¹ = permIndex σ := by
  simp [permIndex, Equiv.Perm.cycleType_inv]

/-- Conjugate permutations have the same ramification index. -/
@[category API, AMS 20]
theorem permIndex_conj {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permIndex (τ * σ * τ⁻¹) = permIndex σ := by
  simp [permIndex, Equiv.Perm.cycleType_conj]

/-- A single cycle $\sigma$ has ramification index $|\operatorname{supp}(\sigma)| - 1$. -/
@[category API, AMS 20]
theorem permIndex_of_isCycle {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ.IsCycle) :
    permIndex σ = σ.support.card - 1 := by
  simp [permIndex, hσ.cycleType]

/-- Every transposition has ramification index $1$. -/
@[category API, AMS 20]
theorem permIndex_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    permIndex (Equiv.swap i j) = 1 := by
  rw [permIndex_of_isCycle (Equiv.Perm.isCycle_swap hij), Equiv.Perm.support_swap hij]
  simp [hij]

/-- The ramification index of $\sigma$ equals $|\operatorname{supp}(\sigma)| - |\text{cycles}|$. -/
@[category API, AMS 20]
theorem permIndex_eq_card_support_sub {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permIndex σ = σ.support.card - σ.cycleType.card := by
  unfold permIndex
  rw [← Equiv.Perm.sum_cycleType]
  have hge : ∀ x ∈ σ.cycleType, 1 ≤ x := fun x hx =>
    le_trans (by decide : 1 ≤ 2) (Equiv.Perm.two_le_of_mem_cycleType hx)
  suffices ∀ m : Multiset ℕ, (∀ x ∈ m, 1 ≤ x) →
      (m.map (· - 1)).sum = m.sum - m.card ∧ m.card ≤ m.sum from
    (this σ.cycleType hge).1
  intro m
  induction m using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    have ha : 1 ≤ a := h a (Multiset.mem_cons_self a s)
    obtain ⟨hsum, hle⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

/-- If a permutation $\sigma \in S_d$ has full cycle partition $\lambda \vdash d$, then its
ramification index equals the branching defect $b(\lambda) = d - \ell(\lambda)$. -/
@[category API, AMS 20 57]
theorem permIndex_eq_branchDefect_of_fullCycleType {d : ℕ} {σ : Equiv.Perm (Fin d)}
    {μ : Nat.Partition d} (h : fullCycleType σ = μ.parts) :
    permIndex σ = branchDefect μ := by
  rw [permIndex_eq_card_support_sub, branchDefect, ← h, fullCycleType, Multiset.card_add,
    Multiset.card_replicate]
  have hle : σ.support.card ≤ d := by simpa using Finset.card_le_univ σ.support
  omega

/-- Every realization of a candidate branch datum of degree $d \ge 1$ and source genus $h$
generates a genus-$h$ monodromy group in $S_d$. -/
@[category API, AMS 14 20 57]
theorem isGenusMonodromyGroup_of_realizes {d h : ℕ} (hd : 0 < d) {Λ : List (Nat.Partition d)}
    (hΛ : IsCandidateDatum h Λ) {l : List (Equiv.Perm (Fin d))}
    (htype : List.Forall₂ (fun σ μ => fullCycleType σ = μ.parts) l Λ)
    (hprod : l.prod = 1)
    (htrans : MulAction.IsPretransitive (Subgroup.closure {σ | σ ∈ l}) (Fin d)) :
    IsGenusMonodromyGroup h d (Subgroup.closure {σ | σ ∈ l}) := by
  refine ⟨hd, l, rfl, htrans, hprod, ?_⟩
  rw [← hΛ.2]
  congr 1
  clear hΛ hprod htrans
  induction htype with
  | nil => rfl
  | cons hhead _ ih =>
    simp [permIndex_eq_branchDefect_of_fullCycleType hhead, ih]

/-- Every composition factor of a group is a simple group. -/
@[category API, AMS 20]
theorem IsCompositionFactor.isSimpleGroup {G S : Type*} [Group G] [Group S]
    (h : IsCompositionFactor G S) : IsSimpleGroup S := by
  rcases h with ⟨k, H, hH, i, ⟨e⟩⟩
  have := hH.normal_succ i
  have := hH.simple_quot i
  exact e.isSimpleGroup

/-- Every simple group is a composition factor of itself. -/
@[category API, AMS 20]
theorem isCompositionFactor_self_of_isSimpleGroup (G : Type*) [Group G] [IsSimpleGroup G] :
    IsCompositionFactor G G := by
  let H : Fin 2 → Subgroup G := ![⊥, ⊤]
  have hnorm : ∀ i : Fin 1, ((H i.castSucc).subgroupOf (H i.succ)).Normal := by
    intro i; fin_cases i
    change ((⊥ : Subgroup G).subgroupOf (⊤ : Subgroup G)).Normal
    rw [Subgroup.bot_subgroupOf]
    infer_instance
  have htop_iso : (⊤ : Subgroup G) ⧸ (⊥ : Subgroup G).subgroupOf (⊤ : Subgroup G) ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf _)).trans <|
      (QuotientGroup.quotientBot (G := ↥(⊤ : Subgroup G))).trans Subgroup.topEquiv
  refine ⟨1, H, ⟨rfl, rfl, ?_, hnorm, ?_⟩, 0, ⟨htop_iso.symm⟩⟩
  · intro i; fin_cases i; exact bot_le
  · intro i; fin_cases i
    exact htop_iso.isSimpleGroup

/-- A trivial group has no composition factors. -/
@[category API, AMS 20]
theorem not_isCompositionFactor_of_subsingleton {G S : Type*} [Group G] [Group S]
    [Subsingleton G] : ¬ IsCompositionFactor G S := by
  rintro ⟨k, H, hH, i, ⟨_⟩⟩
  have := hH.normal_succ i
  have := hH.simple_quot i
  have : Subsingleton (H i.succ ⧸ (H i.castSucc).subgroupOf (H i.succ)) :=
    QuotientGroup.mk_surjective.subsingleton
  exact false_of_nontrivial_of_subsingleton (H i.succ ⧸ (H i.castSucc).subgroupOf (H i.succ))

/-- No group is a monodromy group of degree $0$. -/
@[category test, AMS 14 20]
theorem not_isGenusMonodromyGroup_zero_degree (g : ℕ)
    (G : Subgroup (Equiv.Perm (Fin 0))) : ¬ IsGenusMonodromyGroup g 0 G := by
  rintro ⟨hn, _⟩
  exact Nat.lt_irrefl 0 hn

/-- The trivial group in $S_1$ is a genus-$0$ monodromy group (corresponding to the identity cover
$\mathbb{P}^1(\mathbb{C}) \to \mathbb{P}^1(\mathbb{C})$). -/
@[category test, AMS 14 20]
theorem isGenusMonodromyGroup_zero_one :
    IsGenusMonodromyGroup 0 1 (⊤ : Subgroup (Equiv.Perm (Fin 1))) := by
  refine ⟨Nat.zero_lt_one, [], ?_, ?_, rfl, rfl⟩
  · apply le_antisymm le_top
    intro σ _
    rw [Subsingleton.elim σ 1]
    exact Subgroup.one_mem _
  · exact ⟨fun _ _ => ⟨1, Subsingleton.elim _ _⟩⟩

/-- For every genus $g \ge 0$, the full group $S_2$ is a genus-$g$ monodromy group (corresponding
to a hyperelliptic double cover $X \to \mathbb{P}^1(\mathbb{C})$ branched at $2g + 2$ points). -/
@[category test, AMS 14 20]
theorem isGenusMonodromyGroup_hyperelliptic (g : ℕ) :
    IsGenusMonodromyGroup g 2 (⊤ : Subgroup (Equiv.Perm (Fin 2))) := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτ_ne : (0 : Fin 2) ≠ 1 := by decide
  have hτ_sq : τ * τ = 1 := Equiv.swap_mul_self 0 1
  refine ⟨by decide, List.replicate (2 * g + 2) τ, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm le_top
    intro σ _
    have hmem : τ ∈ Subgroup.closure {x | x ∈ List.replicate (2 * g + 2) τ} :=
      Subgroup.subset_closure (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    have hcases : ∀ ρ : Equiv.Perm (Fin 2), ρ = 1 ∨ ρ = τ := by decide
    rcases hcases σ with rfl | rfl
    · exact Subgroup.one_mem _
    · exact hmem
  · refine ⟨fun x y => ?_⟩
    fin_cases x <;> fin_cases y
    · exact ⟨1, rfl⟩
    · exact ⟨⟨τ, trivial⟩, by show τ 0 = 1; decide⟩
    · exact ⟨⟨τ, trivial⟩, by show τ 1 = 0; decide⟩
    · exact ⟨1, rfl⟩
  · rw [List.prod_replicate, show 2 * g + 2 = 2 * (g + 1) by omega, pow_mul, sq, hτ_sq, one_pow]
  · rw [List.map_replicate, List.sum_replicate, permIndex_swap hτ_ne, smul_eq_mul, mul_one]
    omega

/-- The alternating group $A_3 \le S_3$ (cyclic of order $3$) is a genus-$0$ monodromy group,
realized by the cyclic triple cover $z \mapsto z^3$ with branch-cycle list $[c, c^{-1}]$. -/
@[category test, AMS 14 20]
theorem isGenusMonodromyGroup_alternating_three :
    IsGenusMonodromyGroup 0 3 (alternatingGroup (Fin 3)) := by
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc_cycle : c.IsCycle := by
    refine ⟨0, by decide, fun x _ => ?_⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  have hc_ind : permIndex c = 2 := by
    rw [permIndex_of_isCycle hc_cycle, show c.support = Finset.univ by decide]; decide
  have hc_mem : c ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]; simp [c]
  refine ⟨by decide, [c, c⁻¹], ?_, ?_, by simp, by simp [permIndex_inv, hc_ind]⟩
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      intro σ hσ
      simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hσ
      rcases hσ with rfl | rfl
      · exact hc_mem
      · exact inv_mem hc_mem
    · intro σ hσ
      have hc_cl : c ∈ Subgroup.closure {x | x ∈ [c, c⁻¹]} := Subgroup.subset_closure (by simp)
      rw [Equiv.Perm.mem_alternatingGroup] at hσ
      rcases (show σ = 1 ∨ σ = c ∨ σ = c⁻¹ by revert σ hσ; decide) with rfl | rfl | rfl
      · exact Subgroup.one_mem _
      · exact hc_cl
      · exact inv_mem hc_cl
  · refine ⟨fun x y => ?_⟩
    fin_cases x <;> fin_cases y
    · exact ⟨1, rfl⟩
    · exact ⟨⟨c, hc_mem⟩, by show c 0 = 1; decide⟩
    · exact ⟨⟨c⁻¹, inv_mem hc_mem⟩, by show c⁻¹ 0 = 2; decide⟩
    · exact ⟨⟨c⁻¹, inv_mem hc_mem⟩, by show c⁻¹ 1 = 0; decide⟩
    · exact ⟨1, rfl⟩
    · exact ⟨⟨c, hc_mem⟩, by show c 1 = 2; decide⟩
    · exact ⟨⟨c, hc_mem⟩, by show c 2 = 0; decide⟩
    · exact ⟨⟨c⁻¹, inv_mem hc_mem⟩, by show c⁻¹ 2 = 1; decide⟩
    · exact ⟨1, rfl⟩

/-- Unit test: six copies of the partition $[2, 1] \vdash 3$ form a Zieve-admissible datum of
degree $3$ and source genus $1$ (branching defect $6 = 2(3 + 1 - 1)$, $\gcd(2, 1) = 1$, and
$\sum (1 - 1/2) = 3 \neq 2$). -/
@[category test, AMS 14 20 57]
theorem isZieveAdmissible_six_transpositions_deg_three :
    let p : Nat.Partition 3 := ⟨{2, 1}, by decide, by decide⟩
    IsZieveAdmissible 1 (List.replicate 6 p) := by
  intro p
  refine ⟨⟨?_, by decide⟩, ?_, by norm_num [partitionLcm, p]⟩
  · intro μ hμ
    rw [(List.mem_replicate.mp hμ).2]
    dsimp [IsNontrivialPartition, p]
    decide
  · intro μ hμ
    rw [(List.mem_replicate.mp hμ).2]
    dsimp [partitionGcd, p]
    decide

/-! ## Main conjectures and related solved results -/

/-- **Zieve's Conjecture on the Hurwitz Existence Problem** (communicated by M. E. Zieve in 2019;
recorded in Petronio 2020, Section 3.9; reduced to three branch points in
[arXiv:2609.23663](https://arxiv.org/abs/2609.23663)):
Every Zieve-admissible candidate branch datum $\Lambda = (\lambda_1, \dots, \lambda_k)$ of degree
$d \ge 2$ over the sphere $S^2$—that is, every candidate datum whose branch partitions each have
$\gcd(\lambda_i) = 1$ and satisfy $\sum_{i=1}^k (1 - 1/\operatorname{lcm}(\lambda_i)) \neq 2$—is
realizable by a connected branched covering $X \to S^2$ (equivalently, by a transitive product-one
tuple of permutations in $S_d$ with cycle types $\lambda_1, \dots, \lambda_k$). -/
@[category research open, AMS 14 20 57]
theorem zieve_hurwitz_conjecture (d h : ℕ) (hd : 2 ≤ d) (Λ : List (Nat.Partition d))
    (hΛ : IsZieveAdmissible h Λ) :
    IsRealizableBranchDatum Λ := by
  sorry

/-- **Zieve's Conjecture for Three Branch Points**
([arXiv:2609.23663](https://arxiv.org/abs/2609.23663)):
Every Zieve-admissible triple $(\lambda_1, \lambda_2, \lambda_3)$ of partitions of $d \ge 2$ is
realizable over $S^2$. Liu, Sun, Xu, Ye, and Zhou (`arXiv:2609.23663`) reduce the full Zieve
conjecture to this three-branch-point case, which remains open. -/
@[category research open, AMS 14 20 57]
theorem zieve_hurwitz_conjecture.variants.three_branch_points (d h : ℕ) (hd : 2 ≤ d)
    (μ₁ μ₂ μ₃ : Nat.Partition d) (hΛ : IsZieveAdmissible h [μ₁, μ₂, μ₃]) :
    IsRealizableBranchDatum [μ₁, μ₂, μ₃] := by
  sorry

/-- **Guralnick–Thompson Conjecture** (1990; proved by Frohardt and Magaard, 2001):
For every fixed genus $g \ge 0$, there are only finitely many isomorphism classes of finite simple
groups other than cyclic groups and alternating groups $A_k$ ($k \ge 5$) that can occur as a
composition factor of a genus-$g$ monodromy group $G \le S_n$. Equivalently, there exists a bound
$N$ depending only on $g$ such that every composition factor $S$ of a genus-$g$ monodromy group
is either cyclic, isomorphic to $A_k$ for some $k \ge 5$, or satisfies $|S| \le N$.

*References:*
- [R. M. Guralnick and J. G. Thompson, *Finite groups of genus zero*,
  J. Algebra **131** (1990), 303–341](https://doi.org/10.1016/0021-8693(90)90178-q)
- [D. Frohardt and K. Magaard, *Composition factors of monodromy groups*,
  Ann. of Math. **154** (2001), 327–345](https://doi.org/10.2307/3062099) -/
@[category research solved, AMS 12 14 20]
theorem guralnick_thompson_conjecture (g : ℕ) :
    ∃ N : ℕ, ∀ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))),
      IsGenusMonodromyGroup g n G →
      ∀ (S : Type) [Group S] [Fintype S],
        IsCompositionFactor G S →
        IsCyclic S ∨ (∃ k ≥ 5, Nonempty (S ≃* alternatingGroup (Fin k))) ∨
          Fintype.card S ≤ N := by
  sorry

/-- **Guralnick–Thompson Conjecture for Genus Zero** (1990; proved by Frohardt and Magaard, 2001):
Only finitely many isomorphism classes of finite simple groups other than cyclic groups and
alternating groups $A_k$ ($k \ge 5$) occur as composition factors of monodromy groups of rational
functions $f : \mathbb{P}^1(\mathbb{C}) \to \mathbb{P}^1(\mathbb{C})$ (genus-$0$ covers).

*Reference:* [R. M. Guralnick and J. G. Thompson, *Finite groups of genus zero*,
J. Algebra **131** (1990), 303–341](https://doi.org/10.1016/0021-8693(90)90178-q) -/
@[category research solved, AMS 12 14 20]
theorem guralnick_thompson_conjecture.variants.genus_zero :
    ∃ N : ℕ, ∀ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))),
      IsGenusMonodromyGroup 0 n G →
      ∀ (S : Type) [Group S] [Fintype S],
        IsCompositionFactor G S →
        IsCyclic S ∨ (∃ k ≥ 5, Nonempty (S ≃* alternatingGroup (Fin k))) ∨
          Fintype.card S ≤ N := by
  sorry

end Arxiv.«2609.23663»
