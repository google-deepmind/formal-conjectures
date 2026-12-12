/-
Copyright 2025 The Formal Conjectures Authors.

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
# Invariant Subspace Problem

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Invariant_subspace_problem),
[Chalendar-Partington](https://arxiv.org/abs/2507.21834)
-/

@[expose] public section

namespace InvariantSubspaceProblem

variable {H : Type*} [NormedAddCommGroup H]

/-- `ClosedInvariantSubspace T` is the type of non-trivial (different from `H` and `{0}`) closed
subspaces of a complex vector space `H` that are invariant under the action of linear map `T`. -/
structure ClosedInvariantSubspace [Module ℂ H] (T : H →L[ℂ] H) where
  toSubspace : Submodule ℂ H
  ne_bot : toSubspace ≠ ⊥
  ne_top : toSubspace ≠ ⊤
  is_closed : IsClosed (toSubspace : Set H)
  is_fixed : toSubspace.map T.toLinearMap ≤ toSubspace

set_option linter.style.formal_proof_palomar false in
/--
Disproof of the invariant subspace problem for separable complex Hilbert spaces: it is not true
that every bounded linear operator `T : H → H` on a separable complex Hilbert space `H` of
dimension at least 2 has a non-trivial closed `T`-invariant subspace (a closed linear subspace
`W` of `H`, different from `H` and `{0}`, such that `T (W) ⊂ W`). One needs the assumption that
the dimension of `H` is at least 2 because otherwise any subspace would be either `H` or `{0}`. -/
@[category research solved, AMS 47,
  formal_proof using lean4 at "https://github.com/miraleung/formal-conjectures-proofs/tree/b5f689741f556d956a9b4a018fdee4c1b2f5a935/invariant-subspace-problem"]
theorem Invariant_subspace_problem :
    ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [TopologicalSpace.SeparableSpace H] [CompleteSpace H],
      2 ≤ Module.rank ℂ H → ∀ (T : H →L[ℂ] H), Nonempty (ClosedInvariantSubspace T) := by
  sorry

/--
Every (bounded) linear operator `T : H → H` on a finite-dimensional normed space `H` of dimension
at least 2 has a non-trivial (closed) `T`-invariant subspace. Since `ℂ` is algebraically closed,
`T` has an eigenvector `v ≠ 0`, and the line `ℂ ∙ v` is such a subspace.

`H` is a complex normed space: with a bare `Module ℂ H` unrelated to the norm, finite-dimensional
subspaces need not be closed, and the statement fails already in complex dimension `2`. -/
@[category research solved, AMS 47]
theorem Invariant_subspace_problem_finite_dimensional [NormedSpace ℂ H] (h : FiniteDimensional ℂ H)
    (hdim : 2 ≤ Module.rank ℂ H) (T : H →L[ℂ] H) : Nonempty (ClosedInvariantSubspace T) := by
  have hnt : Nontrivial H := by
    rw [← rank_pos_iff_nontrivial (R := ℂ)]
    exact lt_of_lt_of_le (by norm_num) hdim
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T : H →ₗ[ℂ] H)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have h2 : 2 ≤ Module.finrank ℂ H := by
    have := hdim
    rw [← Module.finrank_eq_rank] at this
    exact_mod_cast this
  refine ⟨⟨Submodule.span ℂ {v}, ?_, ?_, Submodule.closed_of_finiteDimensional _, ?_⟩⟩
  · rw [Ne, Submodule.span_singleton_eq_bot]
    exact hv0
  · intro htop
    have h1 := finrank_span_singleton (K := ℂ) hv0
    rw [htop, finrank_top] at h1
    omega
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    show T v ∈ Submodule.span ℂ {v}
    rw [show T v = c • v from hv.apply_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

@[category API, AMS 47]
lemma TopologicalSpace.nontrivial_of_not_separableSpace {H : Type*} [TopologicalSpace H]
    (h : ¬ TopologicalSpace.SeparableSpace H) : Nontrivial H := by
  rw [← not_subsingleton_iff_nontrivial]
  contrapose! h
  infer_instance

/--
Every bounded linear operator `T : H → H` on a non-separable Hilbert space `H` has a
non-trivial closed `T`-invariant subspace. Such an invariant space is given by considering the
closure of the linear span of the orbit of any single non-zero vector. -/
@[category research solved, AMS 47]
theorem Invariant_subspace_problem_non_separable [InnerProductSpace ℂ H] [CompleteSpace H]
    (h : ¬TopologicalSpace.SeparableSpace H) (T : H →L[ℂ] H) :
    Nonempty (ClosedInvariantSubspace T) := by
  have := TopologicalSpace.nontrivial_of_not_separableSpace h
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  -- W = closure of span of orbit {x, Tx, T²x, ...}
  set S := Set.range (fun n : ℕ => (T ^ n) x) with hS_def
  set W := (Submodule.span ℂ S).topologicalClosure with hW_def
  refine ⟨⟨W, ?_, ?_, isClosed_closure, ?_⟩⟩
  · -- x ∈ W and x ≠ 0
    have : x ∈ (W : Submodule ℂ H) :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩)
    grind [Submodule.mem_bot]
  · --W is separable (orbit countable → span separable → closure separable) but H isn't
    have hsep : TopologicalSpace.IsSeparable (W : Set H) :=
      ((Set.countable_range _).isSeparable).span.closure
    contrapose h
    simpa [h, TopologicalSpace.isSeparable_univ_iff] using hsep
  · -- T maps orbit into orbit, hence span into span, hence closure into closure
    calc Submodule.map T.toLinearMap (Submodule.span ℂ S).topologicalClosure
        ≤ (Submodule.map T.toLinearMap (Submodule.span ℂ S)).topologicalClosure :=
          Submodule.topologicalClosure_map T _
      _ ≤ (Submodule.span ℂ S).topologicalClosure := by
            apply Submodule.topologicalClosure_mono
            rw [Submodule.map_span]
            gcongr
            rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
            exact ⟨n + 1, by simp [pow_succ']⟩

set_option linter.style.formal_proof_palomar false in
/--
Every normal linear operator `T : H → H` on a Hilbert space `H` of dimension at least 2 has a
non-trivial closed `T`-invariant subspace. If `T` is a multiple of the identity, one can take any
non-trivial subspace. If not, one can take any nontrivial spectral subspace of `T`. -/
@[category research solved, AMS 47, formal_proof using lean4 at
"https://github.com/baobingzhang/jsp-000024-lomonosov-lean/blob/8b43adc9781d70deb3d23bcdf38ec6195683669b/InvariantSubspaceLomonosov.lean#L422-L424",
formal_proof using lean4 at
"https://github.com/zblore/fc-isp-normal/blob/399f8bd8b68d4e24f33a6077e01a4adf3ae51df6/ISPNormal/Normal.lean#L143-L144"]
theorem Invariant_subspace_problem_normal_operator [InnerProductSpace ℂ H] [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℂ H) (T : H →L[ℂ] H) [IsStarNormal T]:
    Nonempty (ClosedInvariantSubspace T) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
There exists a bounded linear operator `T` on the l1 space `(lp (fun (_ : ℕ) => ℂ) 1))` without
non-trivial closed `T`-invariant subspace [Read 1985](https://doi.org/10.1112/blms/17.4.305), see
also the first counterexample by Enflo [Enflo 1987](https://doi.org/10.1007%2FBF02392260), submitted
in 1981. -/
@[category research solved, AMS 47, formal_proof using lean4 at
"https://github.com/zblore/fc-read-l1/blob/57ceaa0ecdea86e90d82c1fd241c17e3bdb93e2d/ReadL1/Main.lean#L24-L27",
  formal_proof using lean4 at
"https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-19-000030"]
theorem Invariant_subspace_problem_l1 :
    ∃ (T : (lp (fun (_ : ℕ) => ℂ) 1) →L[ℂ] (lp (fun (_ : ℕ) => ℂ) 1)),
    IsEmpty (ClosedInvariantSubspace T) := by
  sorry

end InvariantSubspaceProblem
