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
# Problem 11.31

by D. I. Zaitsev

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.31.
-/

@[expose] public section

namespace Kourovka.«11.31»

/-- A group is *locally nilpotent* if every finitely generated subgroup is nilpotent. -/
def IsLocallyNilpotent (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Group.IsNilpotent H

/-- $N \le K$ and $K/N$ is locally nilpotent, where $N$ is normal in $K$. -/
def LocallyNilpotentFactor {G : Type*} [Group G] (N K : Subgroup G) : Prop :=
  N ≤ K ∧ ∃ hN : (N.subgroupOf K).Normal,
    haveI := hN
    IsLocallyNilpotent (K ⧸ N.subgroupOf K)

/-- A group is *radical* (in the sense of Plotkin) if it has an ascending series of normal
subgroups from $1$ to $G$ with locally nilpotent factors. At limit ordinals the series is the
union of the preceding terms. -/
def IsRadical (G : Type) [Group G] : Prop :=
  ∃ (α : Ordinal.{0}) (S : Ordinal.{0} → Subgroup G),
    S 0 = ⊥ ∧ S α = ⊤ ∧ Monotone S ∧
    (∀ β ≤ α, (S β).Normal) ∧
    (∀ β < α, LocallyNilpotentFactor (S β) (S (Order.succ β))) ∧
    (∀ β ≤ α, Order.IsSuccLimit β → S β = ⨆ (γ : Ordinal.{0}) (_ : γ < β), S γ)

/-- A group is *polycyclic* if it has a finite series of subgroups
$1 = S_0 \le S_1 \le \cdots \le S_n = G$ such that each $S_i$ is normal in $S_{i+1}$ and
the quotient $S_{i+1}/S_i$ is cyclic. -/
def IsPolycyclic (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (S : Fin (n + 1) → Subgroup G),
    S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧
    ∀ i : Fin n, S i.castSucc ≤ S i.succ ∧
      ∃ hN : ((S i.castSucc).subgroupOf (S i.succ)).Normal,
        haveI := hN
        IsCyclic ((S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))

/--
Is a radical group polycyclic if it is a product of two polycyclic subgroups?

The answer is affirmative for soluble and for hyperabelian groups (D. I. Zaitsev, Math. Notes,
29, no. 4 (1981), 247–252; J. C. Lennox, J. E. Roseblade, Math. Z., 170 (1980), 153–154).
-/
@[category research open, question, AMS 20]
theorem kourovka_11_31 :
    ∀ (G : Type) [Group G], IsRadical G →
      ∀ A B : Subgroup G, IsPolycyclic A → IsPolycyclic B →
        (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) →
        IsPolycyclic G := by
  sorry

/-- Every nilpotent group is locally nilpotent. -/
@[category test, AMS 20]
theorem isLocallyNilpotent_of_isNilpotent (G : Type*) [Group G] [Group.IsNilpotent G] :
    IsLocallyNilpotent G := by
  intro H _
  infer_instance

end Kourovka.«11.31»
