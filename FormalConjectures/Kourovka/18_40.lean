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
# Conjecture 18.40

by D. Calegari

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.40.
-/

@[expose] public section

namespace Kourovka.«18.40»

variable {G : Type*} [Group G]

/-- The commutator length of `g`: the least number of commutators whose product is `g`. It has the
junk value `0` if `g` does not lie in the commutator subgroup. -/
noncomputable def commutatorLength (g : G) : ℕ :=
  sInf {n | ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ commutatorSet G) ∧ l.prod = g}

/-- The stable commutator length of `g` is the real number `s`: the sequence $cl(g^n)/n$ converges
to `s`. -/
def IsStableCommutatorLength (g : G) (s : ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ (commutatorLength (g ^ n) : ℝ) / n) Filter.atTop (nhds s)

/--
The commutator length $cl(g)$ of $g\in[G,G]$ is the least number of commutators in $G$ whose product
is $g$, and the stable commutator length is $scl(g):=\lim_{n\to\infty}cl(g^{n})/n$. Conjecture: Let
$G$ be a hyperbolic group. Then the stable commutator length takes on rational values on $[G,G]$.
-/
@[category research open, AMS 20]
theorem kourovka_18_40 :
    ∀ (G : Type) (_ : Group G), Group.IsHyperbolic G → ∀ g ∈ commutator G,
      ∃ q : ℚ, IsStableCommutatorLength g q := by
  sorry

/-- The conjecture is true for free groups (D. Calegari, J. Amer. Math. Soc., 22, no. 4 (2009),
941–961). -/
@[category research solved, AMS 20]
theorem kourovka_18_40.variants.free_group :
    ∀ (α : Type) (g : FreeGroup α), g ∈ commutator (FreeGroup α) →
      ∃ q : ℚ, IsStableCommutatorLength g q := by
  sorry

/-- Every element of $[G,G]$ is a product of commutators, so its commutator length is not a junk
value. -/
@[category test, AMS 20]
theorem exists_list_of_mem_commutator {g : G} (hg : g ∈ commutator G) :
    ∃ l : List G, l.length = commutatorLength g ∧ (∀ x ∈ l, x ∈ commutatorSet G) ∧ l.prod = g := by
  refine Nat.sInf_mem (s := {n | ∃ l : List G, l.length = n ∧ _}) ?_
  rw [commutator_eq_closure, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hg
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
  refine ⟨_, l, rfl, fun x hx ↦ (hl x hx).elim id fun h ↦ ?_, rfl⟩
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, a, by rw [← commutatorElement_inv, hab, inv_inv]⟩

/-- The identity element has stable commutator length `0`. -/
@[category test, AMS 20]
theorem isStableCommutatorLength_one : IsStableCommutatorLength (1 : G) 0 := by
  have h : commutatorLength (1 : G) = 0 := Nat.sInf_eq_zero.2 (Or.inl ⟨[], by simp⟩)
  simp [IsStableCommutatorLength, h]

end Kourovka.«18.40»
