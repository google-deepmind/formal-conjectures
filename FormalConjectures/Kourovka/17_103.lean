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
# Problem 17.103

by D. O. Revin

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.103.
-/

@[expose] public section

namespace Kourovka.«17.103»

/-- A subgroup is a *$\pi$-subgroup* if every prime divisor of its order belongs to $\pi$. -/
def IsPiSubgroup {G : Type*} [Group G] (π : Set ℕ) (H : Subgroup G) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p ∈ π

/-- A subgroup is a *Hall $\pi$-subgroup* if it is a $\pi$-subgroup and no prime divisor of its
index belongs to $\pi$. -/
def IsHallPi {G : Type*} [Group G] (π : Set ℕ) (H : Subgroup G) : Prop :=
  IsPiSubgroup π H ∧ ∀ p : ℕ, p.Prime → p ∣ H.index → p ∉ π

/-- A finite group is a *$D_\pi$-group* if any two of its maximal $\pi$-subgroups are conjugate
(Kourovka Notebook, Archive 3.62). -/
def IsDPi (π : Set ℕ) (G : Type*) [Group G] : Prop :=
  ∀ H K : Subgroup G, Maximal (IsPiSubgroup π) H → Maximal (IsPiSubgroup π) K →
    ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K

/--
Does there exist a continuum of sets $\pi$ of primes for which every finite group possessing a
Hall $\pi$-subgroup is a $D_\pi$-group?

It has been proved that, for any integer $x$, if $\pi$ is the set of all prime numbers $p > x$,
then any finite group containing a Hall $\pi$-subgroup is a $D_\pi$-group
(K. A. Ilenko, N. V. Maslova, Siberian Math. J., 62, no. 1 (2021), 44–51).
-/
@[category research open, question, AMS 20]
theorem kourovka_17_103 :
    ∃ S : Set (Set ℕ), Cardinal.mk S = Cardinal.continuum ∧
      ∀ π ∈ S, (∀ p ∈ π, p.Prime) ∧
        ∀ (G : Type) (_ : Group G), Finite G →
          (∃ H : Subgroup G, IsHallPi π H) → IsDPi π G := by
  sorry

/-- The trivial subgroup is a $\pi$-subgroup for every $\pi$. -/
@[category test, AMS 20]
theorem isPiSubgroup_bot {G : Type*} [Group G] (π : Set ℕ) :
    IsPiSubgroup π (⊥ : Subgroup G) := by
  intro p hp h
  simp only [Subgroup.card_bot] at h
  exact (hp.not_dvd_one h).elim

end Kourovka.«17.103»
