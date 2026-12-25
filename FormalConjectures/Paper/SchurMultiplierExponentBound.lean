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
# A uniform power bound for Schur multiplier exponents

Kourovka Notebook Problem 20.114 asks whether there is a positive integer $c$ such that, for
every positive integer $q$, the exponent of the Schur multiplier of a finite group of exponent
$q$ divides $q^c$.

The Schur multiplier of a group $G$ is the second integral homology group $H_2(G,\mathbb{Z})$.
The exponent of a finite group is the least positive integer that kills every element. The
classical Schur exponent conjecture, that the exponent of the Schur multiplier divides the
exponent of the group, is false. Moravec (2007) proved that the multiplier exponent is bounded
by a function of the group exponent alone. The December 2026 Kourovka Notebook lists Problem
20.114 with no solution comment.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 20.114.
- P. Moravec, *Schur multipliers and power endomorphisms of groups*, J. Algebra **308** (2007),
  12--25.
- M. R. Vaughan-Lee, *Schur's exponent conjecture — counterexamples of exponent 5 and exponent
  9*, 2020. arXiv:2008.06848.
- M. R. Vaughan-Lee, *Schur's exponent conjecture II*, 2021. arXiv:2111.11098.
-/

@[expose] public section

noncomputable section

namespace SchurMultiplierExponentBound

/-- The Schur multiplier of `G` is the second integral homology group $H_2(G,\mathbb{Z})$. -/
abbrev SchurMultiplier (G : Type) [Group G] : Type :=
  groupHomology (Rep.trivial ℤ G ℤ) 2

/-- A subsingleton group has exponent $1$. -/
@[category test, AMS 20]
theorem exponent_eq_one_of_subsingleton (G : Type) [Group G] [Subsingleton G] :
    Monoid.exponent G = 1 :=
  Monoid.exp_eq_one_of_subsingleton

/-- The cyclic group of order $n$ has exponent $n$. -/
@[category test, AMS 20]
theorem exponent_multiplicative_zmod (n : ℕ) :
    Monoid.exponent (Multiplicative (ZMod n)) = n := by
  rw [Monoid.exponent_multiplicative, ZMod.exponent]

/-- The exponent of a finite group divides its order. -/
@[category test, AMS 20]
theorem exponent_dvd_card (G : Type) [Group G] [Finite G] :
    Monoid.exponent G ∣ Nat.card G := by
  let _ : Fintype G := Fintype.ofFinite G
  simpa [Nat.card_eq_fintype_card] using Group.exponent_dvd_card (G := G)

/-- Every element of a group is killed by the exponent. -/
@[category test, AMS 20]
theorem pow_exponent_eq_one {G : Type} [Group G] (g : G) :
    g ^ Monoid.exponent G = 1 :=
  Monoid.pow_exponent_eq_one g

/-- The Schur multiplier of a trivial group has exponent $1$. -/
@[category test, AMS 20]
theorem schurMultiplier_exponent_of_subsingleton (G : Type) [Group G] [Subsingleton G] :
    AddMonoid.exponent (SchurMultiplier G) = 1 := by
  have hzero :=
    isZero_groupHomology_succ_of_subsingleton (Rep.trivial ℤ G ℤ) 1
  have : Subsingleton (SchurMultiplier G) :=
    (ModuleCat.isZero_iff_subsingleton).1 hzero
  exact AddMonoid.exp_eq_one_of_subsingleton

/-- **Kourovka Notebook Problem 20.114.** Is there a positive integer $c$ such that for any
positive integer $q$ the exponent of the Schur multiplier of a finite group of exponent $q$
divides $q^c$? -/
@[category research open, question, AMS 20]
theorem kourovka_20_114 :
    ∃ c : ℕ, 0 < c ∧
      ∀ q : ℕ, 0 < q →
        ∀ (G : Type) [Group G] [Finite G],
          Monoid.exponent G = q →
            AddMonoid.exponent (SchurMultiplier G) ∣ q ^ c := by
  sorry

end SchurMultiplierExponentBound
