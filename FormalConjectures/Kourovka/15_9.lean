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
# Problem 15.9

by V. G. Bardakov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.9.
-/

@[expose] public section

namespace Kourovka.«15.9»

/--
An automorphism $\varphi$ of the free group $F_n$ on the free generators $x_1, \ldots, x_n$ is
*conjugating* if $\varphi(x_i) = t_i^{-1} x_{\pi(i)} t_i$ for some permutation $\pi$ and some
elements $t_i \in F_n$.
-/
def IsConjugating {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) : Prop :=
  ∃ (π : Equiv.Perm (Fin n)) (t : Fin n → FreeGroup (Fin n)),
    ∀ i, φ (FreeGroup.of i) = (t i)⁻¹ * FreeGroup.of (π i) * t i

/-- The group of all conjugating automorphisms of the free group $F_n$. -/
def conjugatingAutomorphisms (n : ℕ) : Subgroup (MulAut (FreeGroup (Fin n))) where
  carrier := {φ | IsConjugating φ}
  one_mem' := ⟨1, fun _ => 1, by intro i; simp⟩
  mul_mem' := by
    rintro φ ψ ⟨π, t, ht⟩ ⟨σ, u, hu⟩
    refine ⟨π * σ, fun i => t (σ i) * φ (u i), ?_⟩
    intro i
    change φ (ψ (FreeGroup.of i)) = _
    rw [hu i, map_mul, map_mul, map_inv, ht (σ i)]
    simp only [Equiv.Perm.mul_apply]
    group
  inv_mem' := by
    rintro φ ⟨π, t, ht⟩
    refine ⟨π⁻¹, fun j => (φ⁻¹ (t (π⁻¹ j)))⁻¹, ?_⟩
    intro j
    have h := congrArg (fun x => φ⁻¹ x) (ht (π⁻¹ j))
    simp only [map_mul, map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    have hcancel : φ⁻¹ (φ (FreeGroup.of (π.symm j))) = FreeGroup.of (π.symm j) :=
      φ.symm_apply_apply _
    rw [hcancel] at h
    simp only [Equiv.Perm.inv_def, inv_inv]
    rw [h]
    group

/-- A group is *linear* if it embeds into $\mathrm{GL}_m(K)$ for some field $K$ and some
positive integer $m$. -/
def IsLinear (G : Type*) [Group G] : Prop :=
  ∃ (K : Type) (_ : Field K) (m : ℕ), 0 < m ∧
    ∃ f : G →* GL (Fin m) K, Function.Injective f

/--
The braid group $B_n$ is linear for any $n \geqslant 2$, while the group of all automorphisms
$\mathrm{Aut}\, F_n$ is not linear for $n \geqslant 3$. Is the group of all conjugating
automorphisms of the free group $F_n$ linear for $n \geqslant 3$?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_9 :
    ∀ n : ℕ, 3 ≤ n → IsLinear (conjugatingAutomorphisms n) := by
  sorry

/-- Every inner automorphism of a free group is a conjugating automorphism. -/
@[category test, AMS 20]
theorem conj_mem_conjugatingAutomorphisms {n : ℕ} (g : FreeGroup (Fin n)) :
    MulAut.conj g ∈ conjugatingAutomorphisms n := by
  refine ⟨1, fun _ => g⁻¹, ?_⟩
  intro i
  simp [MulAut.conj_apply]

end Kourovka.«15.9»
