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
# The sample compression conjecture

A sample compression scheme of size $k$ for a concept class maps each finite labelled sample that
is consistent with the class to at most $k$ of its examples. A reconstruction map then recovers the
labels of the whole sample from the kept examples. Floyd and Warmuth asked whether every class of
Vapnik–Chervonenkis (VC) dimension $d$ has a scheme of size $O(d)$.

*References:*
- [LW86] N. Littlestone, M. K. Warmuth, *Relating Data Compression and Learnability*, unpublished
  manuscript, 1986.
- [FW95] S. Floyd, M. K. Warmuth, *Sample Compression, Learnability, and the Vapnik-Chervonenkis
  Dimension*, Machine Learning 21 (1995), 269–304, https://doi.org/10.1007/BF00993593
- [Wa03] M. K. Warmuth, *Compressing to VC Dimension Many Points*, COLT 2003, 743–744,
  https://doi.org/10.1007/978-3-540-45167-9_60,
  https://mwarmuth.bitbucket.io/pubs/open/P1.pdf
- [MY16] S. Moran, A. Yehudayoff, *Sample compression schemes for VC classes*, Journal of the ACM 63
  (2016), Article 21, https://arxiv.org/abs/1503.06960
- [Ca26] Y. Cai, V. Gupta, Y. Jiang, C. Liaw, A. Mehta, S. Moran, G. Velegkas, D. Wang,
  M. K. Warmuth, *Near-Quadratic Sample Compression for All VC Classes*, 2026,
  https://arxiv.org/abs/2611.25011
-/

@[expose] public section

namespace SampleCompression

variable {α : Type*} {𝒞 : Set (Set α)} {k k' b b' : ℕ}

/-- The concept `C` gives every example in the finite labelled sample `S` its label. -/
def IsConsistent (C : Set α) (S : Finset (α × Bool)) : Prop :=
  ∀ p ∈ S, (p.1 ∈ C ↔ p.2 = true)

/-- The labelled sample `S` is realizable by the class `𝒞` if some concept in `𝒞` is consistent
with it. -/
def IsRealizable (𝒞 : Set (Set α)) (S : Finset (α × Bool)) : Prop :=
  ∃ C ∈ 𝒞, IsConsistent C S

/-- The class `𝒞` has a sample compression scheme that keeps at most `k` labelled examples and at
most `b` bits of side information.

The compression map `κ` sends a realizable sample `S` to a subset of `S` and a bit string. The
reconstruction map `ρ` sees only this output, and returns a set that gives every example in `S` its
label. This set need not belong to `𝒞`. -/
def HasSampleCompression (𝒞 : Set (Set α)) (k b : ℕ) : Prop :=
  ∃ (κ : Finset (α × Bool) → Finset (α × Bool) × List Bool)
    (ρ : Finset (α × Bool) → List Bool → Set α),
    ∀ S, IsRealizable 𝒞 S →
      (κ S).1 ⊆ S ∧ (κ S).1.card ≤ k ∧ (κ S).2.length ≤ b ∧ IsConsistent (ρ (κ S).1 (κ S).2) S

/-- A scheme remains valid when the bounds on its output increase. -/
@[category API, AMS 5 68]
theorem HasSampleCompression.mono (hk : k ≤ k') (hb : b ≤ b') (h : HasSampleCompression 𝒞 k b) :
    HasSampleCompression 𝒞 k' b' := by
  obtain ⟨κ, ρ, h⟩ := h
  refine ⟨κ, ρ, fun S hS ↦ ?_⟩
  obtain ⟨hsub, hcard, hlen, hcons⟩ := h S hS
  exact ⟨hsub, hcard.trans hk, hlen.trans hb, hcons⟩

/-- A class of VC dimension $0$ has a scheme that keeps nothing. -/
@[category test, AMS 5 68]
theorem hasSampleCompression_of_hasVCDimAtMost_zero (h : HasVCDimAtMost 𝒞 0) :
    HasSampleCompression 𝒞 0 0 := by
  have key : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, C ⊆ D := by
    classical
    intro C hC D hD x hxC
    by_contra hxD
    refine h (fun _ ↦ x) (fun s ↦ if 0 ∈ s then C else D) (fun s ↦ ?_) fun i s ↦ ?_
    · split_ifs <;> assumption
    · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      by_cases hs : (0 : Fin (0 + 1)) ∈ s <;> simp [hs, hxC, hxD]
  refine ⟨fun _ ↦ (∅, []), fun _ _ ↦ ⋃₀ 𝒞, fun S ⟨C, hC, hCS⟩ ↦ ⟨by simp, by simp, by simp, ?_⟩⟩
  have : ⋃₀ 𝒞 = C :=
    (Set.sUnion_subset fun D hD ↦ key D hD C hC).antisymm (Set.subset_sUnion_of_mem hC)
  simpa [this] using hCS

/-- The class $\{\emptyset, X\}$ on a one-point domain $X$ has no scheme that keeps nothing. -/
@[category test, AMS 5 68]
theorem not_hasSampleCompression_zero_zero :
    ¬ HasSampleCompression ({∅, Set.univ} : Set (Set Unit)) 0 0 := by
  rintro ⟨κ, ρ, h⟩
  obtain ⟨-, h₁, h₂, h₃⟩ := h {((), true)} ⟨Set.univ, by simp, by simp [IsConsistent]⟩
  obtain ⟨-, h₁', h₂', h₃'⟩ := h {((), false)} ⟨∅, by simp, by simp [IsConsistent]⟩
  simp only [Nat.le_zero, Finset.card_eq_zero, List.length_eq_zero_iff] at h₁ h₂ h₁' h₂'
  simp_all [IsConsistent]

/-- The class of singletons, which has VC dimension $1$ on an infinite domain, has a scheme that
keeps at most one example: the positive example, if there is one. -/
@[category test, AMS 5 68]
theorem hasSampleCompression_singletons :
    HasSampleCompression (Set.range fun a : α ↦ ({a} : Set α)) 1 0 := by
  refine ⟨fun S ↦ (S.filter (·.2 = true), []), fun T _ ↦ {x | (x, true) ∈ T}, ?_⟩
  rintro S ⟨-, ⟨a, rfl⟩, hS⟩
  refine ⟨Finset.filter_subset _ _, Finset.card_le_one.2 ?_, by simp, ?_⟩
  · rintro ⟨x, u⟩ hx ⟨y, v⟩ hy
    simp only [Finset.mem_filter] at hx hy
    have hxa := (hS _ hx.1).2 hx.2
    have hya := (hS _ hy.1).2 hy.2
    simp_all
  · rintro ⟨x, u⟩ hx
    have hxa := hS _ hx
    cases u
    · simp only [Set.mem_ofPred_eq, Finset.mem_filter, and_true, Bool.false_eq_true, iff_false]
      intro hx'
      exact absurd ((hS _ hx').2 rfl) (by simpa using hxa)
    · simpa using hx

/--
**The sample compression conjecture** [FW95]: there is a constant $K$ such that every concept class
of VC dimension at most $d$ has a sample compression scheme that keeps at most $K d$ labelled
examples and uses no side information. Warmuth [Wa03] offered 600 US dollars for a proof or a disproof.
-/
@[category research open, AMS 5 68]
theorem sample_compression_conjecture :
    ∃ K : ℕ, ∀ (α : Type*) (𝒞 : Set (Set α)) (d : ℕ), HasVCDimAtMost 𝒞 d →
      HasSampleCompression 𝒞 (K * d) 0 := by
  sorry

/--
The sharp form of the conjecture [Wa03]: every concept class of VC dimension at most $d$ has a
sample compression scheme that keeps at most $d$ labelled examples and uses no side information.
-/
@[category research open, AMS 5 68]
theorem sample_compression_conjecture.variants.vc_dimension_many :
    ∀ (α : Type*) (𝒞 : Set (Set α)) (d : ℕ), HasVCDimAtMost 𝒞 d →
      HasSampleCompression 𝒞 d 0 := by
  sorry

/--
The weaker form of the conjecture that allows side information: there is a constant $K$ such that
every concept class of VC dimension at most $d$ has a sample compression scheme that keeps at most
$K d$ labelled examples and at most $K d$ bits.
-/
@[category research open, AMS 5 68]
theorem sample_compression_conjecture.variants.side_information :
    ∃ K : ℕ, ∀ (α : Type*) (𝒞 : Set (Set α)) (d : ℕ), HasVCDimAtMost 𝒞 d →
      HasSampleCompression 𝒞 (K * d) (K * d) := by
  sorry

/--
Moran and Yehudayoff [MY16] proved that every concept class of VC dimension at most $d$ has a sample
compression scheme of size $2^{O(d)}$, counting both labelled examples and bits.
-/
@[category research solved, AMS 5 68]
theorem sample_compression_conjecture.variants.exponential :
    ∃ K : ℕ, ∀ (α : Type*) (𝒞 : Set (Set α)) (d : ℕ), HasVCDimAtMost 𝒞 d →
      HasSampleCompression 𝒞 (2 ^ (K * d)) (2 ^ (K * d)) := by
  sorry

/--
A polynomial bound [Ca26]: every concept class of VC dimension at most $d$ has a sample compression
scheme that keeps $O(d^2 \log^2 d)$ labelled examples and $O(d \log^2 d)$ bits. Here $\log d$ means
$\log_2 \max(d, 2)$.
-/
@[category research solved, AMS 5 68]
theorem sample_compression_conjecture.variants.polynomial :
    ∃ K : ℝ, ∀ (α : Type*) (𝒞 : Set (Set α)) (d : ℕ), HasVCDimAtMost 𝒞 d →
      ∃ k b : ℕ, k ≤ K * d ^ 2 * Real.logb 2 (max d 2) ^ 2 ∧
        b ≤ K * d * Real.logb 2 (max d 2) ^ 2 ∧ HasSampleCompression 𝒞 k b := by
  sorry

end SampleCompression
