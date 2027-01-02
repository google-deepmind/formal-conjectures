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
# The spectrum problem for normalized units

Kourovka Notebook Problem 20.5 asks whether a finite group $G$ and the group $V(\mathbb{Z}G)$ of
normalized units of its integral group ring have the same spectrum. The spectrum of a group is
the set of orders of its torsion elements. Infinite-order elements are excluded, because
Mathlib records their order as $0$. A normalized unit is a unit of $\mathbb{Z}G$ whose coefficients
sum to $1$.

Hertweck proved that the spectra coincide when $G$ is solvable. Cohn and Livingstone proved that the order of every normalized torsion unit divides the
exponent of $G$, so the prime-power orders agree. The general
spectrum problem remains open. Kimmerle's prime graph question, Kourovka Problem 20.6, is a
different and weaker question: it asks only whether the two groups have elements of the same
prime orders and the same products of two distinct primes.

*References:*
- [CL65] J. A. Cohn and D. Livingstone, *On the structure of group algebras I*,
  Canad. J. Math. 17 (1965), 583--593.
- [Her08] M. Hertweck, *The orders of torsion units in integral group rings of finite solvable
  groups*, Comm. Algebra 36 (2008), 3585--3588.
- [CJT26] R. Corveleyn, G. Janssens and D. Temmerman, *Representing in low rank I*, 2026.
  arXiv:2512.22052.
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 20.5.
-/

@[expose] public section

namespace SpectrumNormalizedUnits

open MonoidAlgebra

/-- The augmentation of an integral group-ring element is the sum of its coefficients. -/
noncomputable def augmentation (G : Type*) [Group G] : MonoidAlgebra ℤ G →ₐ[ℤ] ℤ :=
  lift ℤ ℤ G 1

/--
The group $V(\mathbb{Z}G)$ of normalized units: units of $\mathbb{Z}G$ with augmentation $1$.
-/
noncomputable def normalizedUnits (G : Type*) [Group G] : Subgroup (MonoidAlgebra ℤ G)ˣ :=
  (Units.map (augmentation G).toRingHom.toMonoidHom).ker

/-- The spectrum of a group is the set of orders of its torsion elements. -/
noncomputable def spectrum (G : Type*) [Monoid G] : Set ℕ :=
  {n | ∃ g : G, IsOfFinOrder g ∧ orderOf g = n}

/-- The identity element belongs to the spectrum of every monoid. -/
@[category test, AMS 16 20]
theorem one_mem_spectrum (G : Type*) [Monoid G] : 1 ∈ spectrum G :=
  ⟨1, IsOfFinOrder.one, orderOf_one⟩

/-- Zero is not an order of a torsion element, so it does not belong to the spectrum. -/
@[category test, AMS 16 20]
theorem zero_not_mem_spectrum (G : Type*) [Monoid G] : 0 ∉ spectrum G := by
  rintro ⟨g, hg, hord⟩
  exact (Nat.ne_of_gt hg.orderOf_pos) hord

/-- The augmentation of the identity element of $\mathbb{Z}G$ is $1$. -/
@[category test, AMS 16 20]
theorem augmentation_one (G : Type*) [Group G] : augmentation G 1 = 1 :=
  map_one _

/-- Every group element, viewed in $\mathbb{Z}G$, is a unit. -/
@[category test, AMS 16 20]
theorem isUnit_single_one {G : Type*} [Group G] (g : G) :
    IsUnit (single g (1 : ℤ)) := by
  have h : IsUnit ((1 : ℤ), g) := Prod.isUnit_iff.mpr ⟨isUnit_one, Group.isUnit g⟩
  simpa [singleHom] using h.map (singleHom : ℤ × G →* MonoidAlgebra ℤ G)

/-- Every group element, viewed in $\mathbb{Z}G$, is a normalized unit. -/
@[category test, AMS 16 20]
theorem single_one_mem_normalizedUnits {G : Type*} [Group G] (g : G) :
    (isUnit_single_one g).unit ∈ normalizedUnits G := by
  rw [normalizedUnits, MonoidHom.mem_ker]
  ext
  simp [augmentation, lift_apply', IsUnit.unit_spec]

/--
Kourovka Notebook Problem 20.5. For a finite group $G$, do $G$ and $V(\mathbb{Z}G)$ have the
same set of orders of torsion elements?
-/
@[category research open, question, AMS 16 20]
theorem kourovka_20_5 :
    ∀ (G : Type) [Group G] [Finite G], spectrum G = spectrum (normalizedUnits G) := by
  sorry

end SpectrumNormalizedUnits
