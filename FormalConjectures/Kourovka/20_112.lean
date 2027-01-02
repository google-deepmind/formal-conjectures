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
# Kourovka Problem 20.112

by A. F. Vasil’ev and T. I. Vasil’eva

Let `𝔉` be a hereditary saturated formation and let `w* 𝔉` denote the class of all finite groups `G`
for which `π(G) ⊆ π(𝔉)` and the normalizers of all Sylow subgroups of `G` are `𝔉`-subnormal in `G`.
It is known that `w* 𝔉` is a formation. Must `w* 𝔉` be a saturated formation?

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 20.112.
-/

@[expose] public section

namespace Kourovka.«20.112»

/-- A finite group, bundled with its group structure. -/
structure FiniteGrp where
  carrier : Type
  group : Group carrier
  finite : Finite carrier

attribute [instance] FiniteGrp.group FiniteGrp.finite

/-- Two bundled finite groups are isomorphic. -/
def Iso (G H : FiniteGrp) : Prop :=
  Nonempty (G.carrier ≃* H.carrier)

/-- A class of finite groups, closed under isomorphism. -/
structure GroupClass where
  mem : FiniteGrp → Prop
  iso_closed : ∀ G H, Iso G H → mem G → mem H

/-- The quotient of a finite group by a normal subgroup. -/
def quotient (G : FiniteGrp) (N : Subgroup G.carrier) (_hN : N.Normal) : FiniteGrp where
  carrier := G.carrier ⧸ N
  group := inferInstance
  finite := inferInstance

/-- A subgroup of a finite group, bundled. -/
def subgroup (G : FiniteGrp) (H : Subgroup G.carrier) : FiniteGrp where
  carrier := H
  group := inferInstance
  finite := inferInstance

/-- A formation is closed under quotients and under intersections of kernels. -/
def IsFormation (F : GroupClass) : Prop :=
  (∀ (G : FiniteGrp) (N : Subgroup G.carrier) [N.Normal], F.mem G → F.mem (quotient G N inferInstance)) ∧
  (∀ (G : FiniteGrp) (N M : Subgroup G.carrier) [N.Normal] [M.Normal],
    F.mem (quotient G N inferInstance) → F.mem (quotient G M inferInstance) → F.mem (quotient G (N ⊓ M) inferInstance))

/-- A hereditary class is closed under subgroups. -/
def IsHereditary (F : GroupClass) : Prop :=
  ∀ (G : FiniteGrp) (H : Subgroup G.carrier), F.mem G → F.mem (subgroup G H)

/-- A formation is saturated if `G / Φ(G)` in the class implies `G` is in the class. -/
def IsSaturated (F : GroupClass) : Prop :=
  ∀ G : FiniteGrp, F.mem (quotient G (frattini G.carrier) inferInstance) → F.mem G

/-- A prime divides the order of some group in the class. -/
def PrimeInClass (F : GroupClass) (p : ℕ) : Prop :=
  ∃ G : FiniteGrp, F.mem G ∧ p ∣ Nat.card G.carrier

/-- Every prime divisor of `|G|` divides the order of some group in `F`. -/
def PrimesInClass (F : GroupClass) (G : FiniteGrp) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card G.carrier → PrimeInClass F p

/-- `H` is `F`-subnormal in `G` if there is a chain from `H` to `G` in which each term is normal
in the next and the quotient of the next by the normal core of the previous term lies in `F`. -/
def IsFSubnormal (F : GroupClass) (G : FiniteGrp) (H : Subgroup G.carrier) : Prop :=
  ∃ n : ℕ, ∃ s : Fin (n + 1) → Subgroup G.carrier,
    s 0 = H ∧ s (Fin.last n) = ⊤ ∧
    ∀ i : Fin n, s i.castSucc ≤ s i.succ ∧
      ∃ hN : ((s i.castSucc).subgroupOf (s i.succ)).Normal,
        letI := hN
        F.mem (quotient (subgroup G (s i.succ))
          ((s i.castSucc).subgroupOf (s i.succ)) hN)

/-- The normalizer of a Sylow `p`-subgroup, bundled as a subgroup of `G`. -/
def sylowNormalizer {G : FiniteGrp} (p : ℕ) (P : Sylow p G.carrier) : Subgroup G.carrier :=
  Subgroup.normalizer (P : Set G.carrier)

/-- `G` belongs to `w* F` if its primes occur in `F` and every Sylow normalizer is `F`-subnormal. -/
def InWStar (F : GroupClass) (G : FiniteGrp) : Prop :=
  PrimesInClass F G ∧
    ∀ p : ℕ, p.Prime → ∀ P : Sylow p G.carrier, IsFSubnormal F G (sylowNormalizer p P)

/--
**Kourovka 20.112.**

If `F` is a hereditary saturated formation, must `w* F` be saturated?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_112 :
    ∀ F : GroupClass, IsFormation F → IsHereditary F → IsSaturated F →
      (∀ G : FiniteGrp,
        InWStar F (quotient G (frattini G.carrier) inferInstance) → InWStar F G) := by
  sorry

/-- Isomorphism of bundled finite groups is reflexive. -/
@[category test, AMS 20]
theorem iso_refl (G : FiniteGrp) : Iso G G :=
  ⟨MulEquiv.refl _⟩

/-- The trivial subgroup is contained in the whole group. -/
@[category test, AMS 20]
theorem bot_le_top_subgroup (G : FiniteGrp) :
    (⊥ : Subgroup G.carrier) ≤ ⊤ :=
  bot_le

/-- The Frattini subgroup is normal. -/
@[category test, AMS 20]
theorem frattini_normal (G : FiniteGrp) : (frattini G.carrier).Normal :=
  inferInstance

end Kourovka.«20.112»
