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
# Kourovka Notebook Problem 21.111(b)

by D. O. Revin and N. Y. Yang

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.111(b).
-/

@[expose] public section

namespace Kourovka.«21.111b»

/-- The inner automorphism subgroup $\mathrm{Inn}(S) \le \mathrm{Aut}(S)$. -/
def innSubgroup (S : Type) [Group S] : Subgroup (MulAut S) :=
  (MulAut.conj : S →* MulAut S).range

/-- A nonidentity automorphism $x \in \mathrm{Aut}(S)$ is a *$\tau$-automorphism* if every
two conjugates of $x$ in $G = \langle x, \mathrm{Inn}(S) \rangle$ generate a subgroup of
order not divisible by $3$. -/
def IsTauAutomorphism {S : Type} [Group S] (x : MulAut S) : Prop :=
  x ≠ 1 ∧
  ∀ g₁ g₂ : ↥(Subgroup.closure ({x} : Set (MulAut S)) ⊔ innSubgroup S),
    ¬ (3 ∣ Nat.card (Subgroup.closure ({g₁.1 * x * g₁.1⁻¹, g₂.1 * x * g₂.1⁻¹} : Set (MulAut S))))

/--
Let $S$ be a finite simple nonabelian group that is not isomorphic to any Suzuki group
${}^2 B_2(q)$. A nonidentity automorphism $x$ of $S$ is called a $\tau$-automorphism if every
two conjugates of $x$ in $\langle x, \mathrm{Inn}(S) \rangle$ generate a subgroup of order
not divisible by $3$. Do $\tau$-automorphisms of odd order exist?

By Thompson's classification of minimal simple groups (1968), the Suzuki groups
${}^2 B_2(2^{2m+1})$ are precisely the finite nonabelian simple groups whose order is not
divisible by $3$, so the condition $S \not\cong {}^2 B_2(q)$ is expressed equivalently as
$3 \mid |S|$.
-/
@[category research open, question, AMS 20]
theorem kourovka_21_111b :
    ∃ (S : Type) (_ : Group S) (_ : Finite S),
      IsSimpleGroup S ∧
      (∃ a b : S, a * b ≠ b * a) ∧
      3 ∣ Nat.card S ∧
      ∃ x : MulAut S, Odd (orderOf x) ∧ IsTauAutomorphism x := by
  sorry

end Kourovka.«21.111b»
