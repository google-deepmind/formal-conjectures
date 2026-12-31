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

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Minimal

/-!
# $\pi$-subgroups, Hall $\pi$-subgroups and $D_\pi$-groups

For a set $\pi$ of primes, a $\pi$-number is a natural number all of whose prime divisors lie in
$\pi$. A subgroup is a $\pi$-subgroup if its order is a $\pi$-number, and a Hall $\pi$-subgroup if
it is a $\pi$-subgroup whose index is divisible by no prime in $\pi$. A finite group is a
$D_\pi$-group if any two of its maximal $\pi$-subgroups are conjugate.

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problems 17.103 and
20.123.
-/

@[expose] public section

namespace Subgroup

/-- A natural number $n$ is a $\pi$-number if every prime divisor of $n$ belongs to $\pi$. -/
def IsPiNumber (π : Set ℕ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ∈ π

/-- A subgroup $H$ of a finite group $G$ is a $\pi$-subgroup if $|H|$ is a $\pi$-number. -/
def IsPiSubgroup {G : Type*} [Group G] (π : Set ℕ) (H : Subgroup G) : Prop :=
  IsPiNumber π (Nat.card H)

/-- A subgroup $H$ of a finite group $G$ is a $\pi$-Hall subgroup if $|H|$ is a $\pi$-number
and $[G : H]$ is coprime to every prime in $\pi$. -/
def IsHallPiSubgroup {G : Type*} [Group G] (π : Set ℕ) (H : Subgroup G) : Prop :=
  IsPiSubgroup π H ∧ ∀ p : ℕ, p.Prime → p ∣ H.index → p ∉ π

end Subgroup

namespace Group

/-- A finite group $G$ is a $D_\pi$-group if any two of its maximal $\pi$-subgroups are
conjugate in $G$. -/
def IsDPiGroup (π : Set ℕ) (G : Type*) [Group G] : Prop :=
  ∀ H K : Subgroup G, Maximal (Subgroup.IsPiSubgroup π) H → Maximal (Subgroup.IsPiSubgroup π) K →
    ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K

end Group
