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
# Conjecture 14.73

by C. E. Praeger

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.73.
-/

@[expose] public section

namespace Kourovka.«14.73»

variable {V : Type*}

/-- The permutation group induced on the neighbours of the vertex `v` of `Γ` by the stabilizer of
`v` in the automorphism group of `Γ`. -/
def localGroup (Γ : SimpleGraph V) (v : V) : Subgroup (Equiv.Perm (Γ.neighborSet v)) where
  carrier := {σ | ∃ φ : Γ ≃g Γ, φ v = v ∧ ∀ w, (σ w : V) = φ w}
  one_mem' := ⟨1, rfl, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro σ τ ⟨φ, hφ, h⟩ ⟨ψ, hψ, h'⟩
    exact ⟨φ * ψ, by simp [RelIso.mul_apply, hφ, hψ], fun w ↦ by simp [RelIso.mul_apply, h, h']⟩
  inv_mem' := by
    rintro σ ⟨φ, hφ, h⟩
    refine ⟨φ⁻¹, ?_, fun w ↦ ?_⟩
    · exact φ.injective (by rw [RelIso.apply_inv_self, hφ])
    · exact φ.injective <| (h _).symm.trans <|
        (congrArg Subtype.val (σ.apply_symm_apply w)).trans (φ.apply_inv_self _).symm

/-- The number of automorphisms of `Γ` that fix the vertex `v`. -/
noncomputable def numFixing (Γ : SimpleGraph V) (v : V) : ℕ :=
  Nat.card {φ : Γ ≃g Γ // φ v = v}

/--
Conjecture: There is a function $f$ on the natural numbers such that, if $\Gamma$ is a finite,
vertex-transitive, locally-quasiprimitive graph of valency $v$, then the number of automorphisms
fixing a given vertex is at most $f(v)$. (By definition, a vertex-transitive graph $\Gamma$ is
locally-quasiprimitive if the stabilizer in $Aut(\Gamma)$ of a vertex $\alpha$ is quasiprimitive in
its action on the set of vertices adjacent to $\alpha$.)

A permutation group is quasiprimitive if it is transitive and each of its non-trivial normal
subgroups is transitive. As usual in this area, the graph is connected; for disjoint unions of
copies of a complete graph the number of automorphisms fixing a vertex is not bounded by a function
of the valency.
-/
@[category research open, AMS 5 20]
theorem kourovka_14_73 :
    ∃ f : ℕ → ℕ, ∀ (V : Type) (_ : Finite V) (Γ : SimpleGraph V), Γ.Connected →
      (∀ u v : V, ∃ φ : Γ ≃g Γ, φ u = v) →
      (∀ v, MulAction.IsQuasiPreprimitive (localGroup Γ v) (Γ.neighborSet v)) →
        ∀ v, numFixing Γ v ≤ f (Nat.card (Γ.neighborSet v)) := by
  sorry

/--
The analogous conjecture for finite, vertex-transitive, locally-primitive graphs was made by R.
Weiss in 1978 and is still open.
-/
@[category research open, AMS 5 20]
theorem kourovka_14_73.variants.weiss :
    ∃ f : ℕ → ℕ, ∀ (V : Type) (_ : Finite V) (Γ : SimpleGraph V), Γ.Connected →
      (∀ u v : V, ∃ φ : Γ ≃g Γ, φ u = v) →
      (∀ v, MulAction.IsPreprimitive (localGroup Γ v) (Γ.neighborSet v)) →
        ∀ v, numFixing Γ v ≤ f (Nat.card (Γ.neighborSet v)) := by
  sorry

/-- The conjecture for locally-quasiprimitive graphs implies the conjecture of Weiss, since a
primitive permutation group is quasiprimitive. -/
@[category test, AMS 5 20]
theorem weiss_of_kourovka_14_73 (h : type_of% kourovka_14_73) :
    type_of% kourovka_14_73.variants.weiss := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun V hV Γ hc ht hp ↦ hf V hV Γ hc ht fun v ↦ have := hp v; inferInstance⟩

end Kourovka.«14.73»
