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
# Conjecture 20.123

by V. I. Zenkov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.123(a).
(Parts (b) and (c) were solved affirmatively by I. N. Belousov and V. I. Zenkov in 2025.)
-/

@[expose] public section

namespace Kourovka.«20.123»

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

/-- The conjugate subgroup $H^g = g H g^{-1}$ of $H$ by $g$. -/
def conjSubgroup {G : Type*} [Group G] (H : Subgroup G) (g : G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

/-- A finite group $G$ is a $D_\pi$-group if any two of its maximal $\pi$-subgroups are
conjugate in $G$. -/
def IsDPiGroup (π : Set ℕ) (G : Type*) [Group G] [Finite G] : Prop :=
  ∀ H K : Subgroup G, Maximal (IsPiSubgroup π) H → Maximal (IsPiSubgroup π) K →
    ∃ g : G, conjSubgroup H g = K

/-- The largest normal $\pi$-subgroup $O_\pi(G)$ of a finite group $G$. -/
noncomputable def O_pi (π : Set ℕ) (G : Type*) [Group G] : Subgroup G :=
  sSup { N : Subgroup G | N.Normal ∧ IsPiSubgroup π N }

/--
Is it true that for any finite $D_\pi$-group $G$ and a $\pi$-Hall subgroup $H$ of $G$, there
are elements $x, y, z \in G$ such that $O_\pi(G) = H \cap H^x \cap H^y \cap H^z$?
-/
@[category research open, AMS 20]
theorem kourovka_20_123_a :
    ∀ (G : Type) [Group G] [Finite G] (π : Set ℕ),
      IsDPiGroup π G →
      ∀ H : Subgroup G, IsHallPiSubgroup π H →
        ∃ x y z : G,
          O_pi π G = H ⊓ conjSubgroup H x ⊓ conjSubgroup H y ⊓ conjSubgroup H z := by
  sorry

end Kourovka.«20.123»
