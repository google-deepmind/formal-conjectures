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

public import FormalConjecturesForMathlib.RepresentationTheory.PBlock
public import Mathlib.RingTheory.Multiplicity

@[expose] public section

/-!
# Height-zero characters and Brauer correspondence

This file defines congruence modulo a maximal ideal in the localized ring of algebraic integers
(`CongruentMod`), height-zero irreducible characters of a $p$-block (`IsHeightZero`,
`heightZeroCharacters`), and the Brauer correspondent of a $p$-block in the normalizer of its
defect group (`IsBrauerCorrespondent`).
-/

namespace RepresentationTheory

/-- Two local integers are congruent modulo the maximal ideal. -/
def CongruentMod (P : Ideal AlgIntRing) (z w : ℂ) : Prop :=
  InLocalRing P z ∧ InLocalRing P w ∧ InLocalMaxIdeal P (z - w)

/-- Height zero: $v_p(\chi(1)) = v_p(|G|) - v_p(|D|)$. -/
def IsHeightZero {G : Type} [Group G] [Fintype G]
    (p : ℕ) (D : Subgroup G) (χ : G → ℂ) : Prop :=
  ∃ d : ℕ, χ 1 = d ∧
    multiplicity p d = multiplicity p (Fintype.card G) - multiplicity p (Nat.card D)

open Classical in
/-- The height-zero characters in a block. -/
noncomputable def heightZeroCharacters {G : Type} [Group G] [Fintype G]
    (p : ℕ) (D : Subgroup G) (B : Finset (G → ℂ)) : Finset (G → ℂ) :=
  B.filter (IsHeightZero p D)

open Classical in
/-- The Brauer correspondent of a block in the normalizer of a defect group. -/
def IsBrauerCorrespondent {G : Type} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G)
    (b : Finset (Subgroup.normalizer (D : Set G) → ℂ)) : Prop :=
  let N := Subgroup.normalizer (D : Set G)
  letI : Fintype N := Fintype.ofFinite N
  IsPBlock p P b ∧
    IsDefectGroup p P b (D.subgroupOf N) ∧
    ∀ n : N,
      CongruentMod P (blockIdempotentCoeff b n)
        (if (n : G) ∈ Subgroup.centralizer (D : Set G) then blockIdempotentCoeff B n else 0)

end RepresentationTheory
