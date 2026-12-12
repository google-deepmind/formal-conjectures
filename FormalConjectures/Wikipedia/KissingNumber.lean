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
# Kissing Number

The *kissing number* $\tau_d$ in dimension $d$ is the maximum number of non-overlapping unit
spheres in $\mathbb{R}^d$ that can simultaneously touch a central unit sphere. The *lattice
kissing number* $\tau_d^{\mathrm{lat}}$ restricts the sphere centers to a full-rank Euclidean
lattice in $\mathbb{R}^d$ (equivalently, the maximum number of minimal nonzero vectors of a
full-rank lattice in $\mathbb{R}^d$).

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Kissing_number)
- Barnes, E. S. and Wall, G. E. (1959), "Some extreme forms defined in terms of Abelian groups",
  *J. Austral. Math. Soc.* **1**: 47–63.
- Watson, G. L. (1971), "The number of minimum points of a positive quadratic form",
  *Dissertationes Math.* (Rozprawy Mat.) **84**, 46 pp.
- Best, M. R. (1980), "Binary codes with a minimum distance of four",
  *IEEE Trans. Inform. Theory* **26**(6): 738–742.
- Conway, J. H. and Sloane, N. J. A. (1999), *Sphere Packings, Lattices and Groups*, 3rd ed.,
  Grundlehren der mathematischen Wissenschaften, vol. 290, Springer-Verlag.
- Musin, O. R. (2008), "The kissing number in four dimensions",
  *Ann. of Math.* (2) **168**(1): 1–32.
- Leijenhorst, N. and de Laat, D. (2024), "Solving clustered low-rank semidefinite programs
  arising from polynomial optimization", *Math. Program. Comput.* **16**: 503–534.
-/

@[expose] public section

namespace KissingNumber

/-- A finite set of centers `S` in $\mathbb{R}^d$ forms a **kissing configuration** of unit spheres
touching the origin-centered unit sphere if every center has Euclidean norm $2$ and every pair of
distinct centers is at distance at least $2$. -/
def IsKissingConfig {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x ∈ S, ‖x‖ = 2) ∧ (S : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y => 2 ≤ dist x y

/-- The **kissing number** $\tau_d$ in dimension $d$: the maximum cardinality of a kissing
configuration in $\mathbb{R}^d$. In particular, $\tau_0 = 0$ and $\tau_1 = 2$. -/
noncomputable def kissingNumber (d : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)), IsKissingConfig S ∧ S.card = n}

/-- A finite set of vectors `S` in $\mathbb{R}^d$ forms a **lattice kissing configuration** if it
is the complete set of vectors of norm $2$ in a full-rank $\mathbb{Z}$-lattice
`Submodule.span ℤ (Set.range b)` whose nonzero vectors all have norm at least $2$ (i.e. a lattice
sphere packing of unit spheres, normalized so that minimal nonzero vectors have length $2$). -/
def IsLatticeKissingConfig {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
    (∀ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 → 2 ≤ ‖v‖) ∧
    ∀ x, x ∈ S ↔ x ∈ Submodule.span ℤ (Set.range b) ∧ ‖x‖ = 2

/-- The **lattice kissing number** $\tau_d^{\mathrm{lat}}$ in dimension $d$: the maximum number of
minimal nonzero vectors of a full-rank Euclidean lattice in $\mathbb{R}^d$. In particular,
$\tau_0^{\mathrm{lat}} = 0$ and $\tau_1^{\mathrm{lat}} = 2$. -/
noncomputable def latticeKissingNumber (d : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)), IsLatticeKissingConfig S ∧ S.card = n}

/-- Every lattice kissing configuration is a kissing configuration, so
$\tau_d^{\mathrm{lat}} \le \tau_d$ for every $d$. -/
@[category API, AMS 52]
theorem latticeKissingNumber_le_kissingNumber (d : ℕ) :
    latticeKissingNumber d ≤ kissingNumber d := by
  sorry

/-- Boundary check: $\tau_0 = 0$. -/
@[category test, AMS 52]
theorem kissingNumber_zero : kissingNumber 0 = 0 := by
  sorry

/-- Boundary check: $\tau_0^{\mathrm{lat}} = 0$. -/
@[category test, AMS 52]
theorem latticeKissingNumber_zero : latticeKissingNumber 0 = 0 := by
  sorry

/-- Boundary check: $\tau_1 = 2$. -/
@[category test, AMS 52]
theorem kissingNumber_one : kissingNumber 1 = 2 := by
  sorry

/-- Boundary check: $\tau_1^{\mathrm{lat}} = 2$. -/
@[category test, AMS 52]
theorem latticeKissingNumber_one : latticeKissingNumber 1 = 2 := by
  sorry

def lattice_kissing_number_dim16.answer : ℕ := sorry

/-- What is the lattice kissing number $\tau_{16}^{\mathrm{lat}}$ in dimension $16$?
The Barnes–Wall lattice $\Lambda_{16}$ attains $\tau(\Lambda_{16}) = 4320$, giving
$\tau_{16}^{\mathrm{lat}} \ge 4320$, while the general three-point SDP bound of Leijenhorst and
de Laat (2024) gives $\tau_{16} \le 7320$. -/
@[category research open, question value, AMS 52]
theorem lattice_kissing_number_dim16 :
    latticeKissingNumber 16 = lattice_kissing_number_dim16.answer := by
  sorry

/-- The lattice kissing number in dimension $16$ is $4320$, attained by the Barnes–Wall lattice
$\Lambda_{16}$. -/
@[category research open, AMS 52]
theorem lattice_kissing_number_dim16_eq : latticeKissingNumber 16 = 4320 := by
  sorry

/-- In dimension $10$, non-lattice kissing configurations strictly beat every lattice:
$\tau_{10}^{\mathrm{lat}} < \tau_{10}$. Best (1980) constructed a non-lattice arrangement of
$500$ unit spheres in $\mathbb{R}^{10}$, whereas the densest known $10$-dimensional lattice
kissing shell has $336$ vectors (Conway and Sloane, 1999). -/
@[category research open, AMS 52]
theorem lattice_kissing_number_dim10_lt_kissing :
    latticeKissingNumber 10 < kissingNumber 10 := by
  sorry

/-- Every $10$-dimensional Euclidean lattice has fewer than $500$ minimal nonzero vectors,
separating $\tau_{10}^{\mathrm{lat}}$ from Best's (1980) non-lattice arrangement of $500$ unit
spheres in $\mathbb{R}^{10}$. -/
@[category research open, AMS 52]
theorem lattice_kissing_number_dim10_lt_500 : latticeKissingNumber 10 < 500 := by
  sorry

def kissing_number_dim5.answer : ℕ := sorry

/-- What is the kissing number $\tau_5$ in dimension $5$? Known bounds are $40 \le \tau_5 \le 44$,
with the lower bound attained by the $D_5$ lattice and the upper bound obtained by semidefinite
programming (Leijenhorst and de Laat, 2024). -/
@[category research open, question value, AMS 52]
theorem kissing_number_dim5 : kissingNumber 5 = kissing_number_dim5.answer := by
  sorry

/-- The kissing number in dimension $4$ is $24$, attained by the $D_4$ lattice (Musin, 2008). -/
@[category research solved, AMS 52]
theorem kissing_number_dim4 : kissingNumber 4 = 24 := by
  sorry

/-- The lattice kissing number in dimension $8$ is $240$, attained by the $E_8$ lattice
(Watson, 1971; in fact $\tau_8 = 240$). -/
@[category research solved, AMS 52]
theorem lattice_kissing_number_dim8 : latticeKissingNumber 8 = 240 := by
  sorry

end KissingNumber
