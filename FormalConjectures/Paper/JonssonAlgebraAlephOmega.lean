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
# Jónsson algebras on $\aleph_\omega$

A Jónsson algebra on a cardinal $\kappa$ is an algebra of cardinality $\kappa$ with countably many
finitary operations such that every proper subalgebra has cardinality strictly less than $\kappa$.
Equivalently, $\kappa$ is not a Jónsson cardinal.

There is a Jónsson algebra on $\aleph_0$, and the existence of a Jónsson algebra on $\kappa$ implies
the existence of one on $\kappa^+$. Whether $\aleph_\omega$ carries a Jónsson algebra is open.
Shelah proved that $\aleph_{\omega+1}$ carries a Jónsson algebra.

*References:*
- [Jo72] B. Jónsson, *Topics in universal algebra*, Lecture Notes in Mathematics 250, Springer, 1972.
- [EH66] P. Erdős and A. Hajnal, *On a problem of B. Jónsson*, Bull. Acad. Polon. Sci. **14** (1966),
  19–23.
- [Sh94] S. Shelah, *Cardinal arithmetic*, Oxford Logic Guides 29, Oxford University Press, 1994.
- [Wikipedia](https://en.wikipedia.org/wiki/J%C3%B3nsson_cardinal)
-/

@[expose] public section

open Cardinal Ordinal

namespace JonssonAlgebraAlephOmega

/-- An algebra with countably many finitary operations. Operation `n` has arity `arity n`. -/
structure CountableFinitaryAlgebra (A : Type*) where
  arity : ℕ → ℕ
  op : (n : ℕ) → (Fin (arity n) → A) → A

/-- A subset closed under every operation of the algebra. -/
def IsSubalgebra {A : Type*} (alg : CountableFinitaryAlgebra A) (B : Set A) : Prop :=
  ∀ n (v : Fin (alg.arity n) → A), (∀ i, v i ∈ B) → alg.op n v ∈ B

/-- A Jónsson algebra: every proper subalgebra has strictly smaller cardinality than the algebra. -/
def IsJonssonAlgebra {A : Type*} (alg : CountableFinitaryAlgebra A) : Prop :=
  ∀ B : Set A, IsSubalgebra alg B → B ≠ Set.univ → #B < #A

/-- The cardinal `κ` carries a Jónsson algebra. -/
def HasJonssonAlgebra (κ : Cardinal) : Prop :=
  ∃ (A : Type) (alg : CountableFinitaryAlgebra A), #A = κ ∧ IsJonssonAlgebra alg

/-- The algebra on `ℕ` with constant `0` and the successor operation. -/
def natAlgebra : CountableFinitaryAlgebra ℕ where
  arity n := if n = 0 then 0 else 1
  op n v :=
    match n with
    | 0 => 0
    | _ + 1 => v ⟨0, by simp⟩ + 1

/-- The whole underlying set is a subalgebra. -/
@[category test, AMS 3]
theorem univ_isSubalgebra {A : Type*} (alg : CountableFinitaryAlgebra A) :
    IsSubalgebra alg Set.univ := by
  intro n v _
  exact Set.mem_univ _

/-- A proper subalgebra of full cardinality witnesses that the algebra is not Jónsson. -/
@[category test, AMS 3]
theorem not_isJonssonAlgebra_of_proper_full {A : Type*} {alg : CountableFinitaryAlgebra A}
    {B : Set A} (hB : IsSubalgebra alg B) (hne : B ≠ Set.univ) (hcard : #B = #A) :
    ¬ IsJonssonAlgebra alg := by
  intro hJ
  exact (hJ B hB hne).ne hcard

/-- The successor algebra on `ℕ` is a Jónsson algebra. -/
@[category test, AMS 3]
theorem natAlgebra_isJonsson : IsJonssonAlgebra natAlgebra := by
  intro B hB hne
  have h0 : (0 : ℕ) ∈ B := by
    have := hB 0 (fun i => nomatch i) (fun i => nomatch i)
    simpa [natAlgebra] using this
  have hsucc : ∀ k, k ∈ B → k + 1 ∈ B := by
    intro k hk
    have := hB 1 (fun _ => k) (fun _ => hk)
    simpa [natAlgebra] using this
  have hall : ∀ k, k ∈ B := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => exact hsucc k ih
  exact (hne (Set.eq_univ_of_forall hall)).elim

/-- There is a Jónsson algebra on $\aleph_0$. -/
@[category test, AMS 3]
theorem hasJonssonAlgebra_aleph0 : HasJonssonAlgebra ℵ₀ :=
  ⟨ℕ, natAlgebra, mk_eq_aleph0 ℕ, natAlgebra_isJonsson⟩

/-- Every nonempty finite set carries a Jónsson algebra. -/
@[category test, AMS 3]
theorem hasJonssonAlgebra_of_finite (A : Type) [Finite A] [Nonempty A] :
    HasJonssonAlgebra (#A) := by
  let alg : CountableFinitaryAlgebra A :=
    { arity := fun _ => 0
      op := fun _ _ => Classical.choice inferInstance }
  refine ⟨A, alg, rfl, ?_⟩
  intro B _ hne
  have hinj : Function.Injective (Subtype.val : B → A) := Subtype.val_injective
  have hle : Nat.card B ≤ Nat.card A := Nat.card_le_card_of_injective _ hinj
  have hneCard : Nat.card B ≠ Nat.card A := by
    intro heq
    have hsurj : Function.Surjective (Subtype.val : B → A) :=
      ((Nat.bijective_iff_injective_and_card _).2 ⟨hinj, heq⟩).2
    apply hne
    ext x
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨y, hy⟩ := hsurj x
      exact hy ▸ y.2
  have hlt : Nat.card B < Nat.card A := lt_of_le_of_ne hle hneCard
  have hBfin : #B < ℵ₀ := Cardinal.lt_aleph0_of_finite _
  have hAfin : #A < ℵ₀ := Cardinal.lt_aleph0_of_finite _
  rw [← Cardinal.toNat_lt_iff_lt_of_lt_aleph0 hBfin hAfin]
  simpa using hlt

/--
Does there exist a Jónsson algebra on $\aleph_\omega$?
-/
@[category research open, question, AMS 3]
theorem jonsson_algebra_aleph_omega : HasJonssonAlgebra (ℵ_ ω) := by
  sorry

end JonssonAlgebraAlephOmega
