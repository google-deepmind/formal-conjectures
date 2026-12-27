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
# Koldobsky's Linear Discrete Slicing Conjecture

Motivated by continuous slicing inequalities for general measures on convex bodies, Alexander
Koldobsky posed the following discrete slicing problem at the 2013 AIM Workshop on Sections of
Convex Bodies: determine the smallest constant $d_n$ such that every origin-symmetric convex body
$K \subset \mathbb{R}^n$ ($n \ge 2$) whose integer lattice points $K \cap \mathbb{Z}^n$ span
$\mathbb{R}^n$ admits a central hyperplane $H = y^\perp$ ($y \neq 0$) satisfying
$$|K \cap \mathbb{Z}^n| \le d_n \operatorname{vol}_n(K)^{1/n} |K \cap H \cap \mathbb{Z}^n|,$$
and in particular decide whether $d_n = O(n)$.

Unlike Bourgain's continuous slicing problem (whose constant is dimension-free), the unit
cross-polytope $B_1^n = \operatorname{conv}\{\pm e_1, \dots, \pm e_n\}$ shows that
$d_n \ge \frac{2n+1}{2n-1} \frac{(n!)^{1/n}}{2} > \frac{n}{2e}$, so $d_n = \Omega(n)$.

*References:*
- A. Koldobsky, posed at the 2013 AIM Workshop on Sections of Convex Bodies; see also
  A. Koldobsky, *A $\sqrt{n}$ estimate for measures of hyperplane sections of convex bodies*,
  Adv. Math. **254** (2014), 33–40,
  [doi:10.1016/j.aim.2013.12.029](https://doi.org/10.1016/j.aim.2013.12.029),
  [arXiv:1309.5271](https://arxiv.org/abs/1309.5271), and
  *Slicing inequalities for measures of convex bodies*,
  Adv. Math. **283** (2015), 473–488,
  [doi:10.1016/j.aim.2015.07.019](https://doi.org/10.1016/j.aim.2015.07.019).
- M. Alexander, M. Henk, and A. Zvavitch,
  *A discrete version of Koldobsky's slicing inequality*,
  Israel J. Math. **222** (2017), no. 1, 261–278,
  [doi:10.1007/s11856-017-1589-5](https://doi.org/10.1007/s11856-017-1589-5),
  [arXiv:1511.02702](https://arxiv.org/abs/1511.02702).
- O. Regev,
  *A note on Koldobsky's lattice slicing inequality*,
  [arXiv:1608.04945](https://arxiv.org/abs/1608.04945) (2016).
- A. Freyer and M. Henk,
  *Polynomial bounds in Koldobsky's discrete slicing problem*,
  Proc. Amer. Math. Soc. **152** (2024), no. 7, 3063–3074,
  [doi:10.1090/proc/16753](https://doi.org/10.1090/proc/16753),
  [arXiv:2303.15976](https://arxiv.org/abs/2303.15976).
-/

@[expose] public section

open MeasureTheory

namespace KoldobskyDiscreteSlicing

/-- The standard integer lattice $\mathbb{Z}^n \subset \mathbb{R}^n$. -/
def intLattice (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range fun z : Fin n → ℤ => WithLp.toLp 2 fun i => (z i : ℝ)

/-- The central hyperplane $y^\perp = \{x \in \mathbb{R}^n : \langle x, y \rangle = 0\}$
orthogonal to $y$. -/
def centralHyperplane {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | inner ℝ x y = 0}

/-- **Koldobsky's Linear Discrete Slicing Conjecture (2013).**
There exists an absolute constant $C > 0$ such that for every dimension $n \ge 2$ and every
compact, convex, origin-symmetric set $K \subset \mathbb{R}^n$ whose integer lattice points
$K \cap \mathbb{Z}^n$ span $\mathbb{R}^n$, there exists a nonzero vector $y \in \mathbb{R}^n$
such that
$$|K \cap \mathbb{Z}^n| \le C n \operatorname{vol}_n(K)^{1/n} |K \cap y^\perp \cap \mathbb{Z}^n|.$$
The spanning hypothesis ensures that $K$ has nonempty interior and positive volume and excludes
arbitrarily thin slabs containing only lower-dimensional lattice configurations. -/
@[category research open, AMS 52]
theorem koldobsky_discrete_slicing_linear :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
        Convex ℝ K → IsCompact K → (∀ x ∈ K, -x ∈ K) →
        Submodule.span ℝ (K ∩ intLattice n) = ⊤ →
        ∃ y : EuclideanSpace ℝ (Fin n), y ≠ 0 ∧
          ((K ∩ intLattice n).ncard : ℝ) ≤
            C * (n : ℝ) * (volume.real K) ^ ((1 : ℝ) / n) *
              ((K ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) := by
  sorry

/-- **General-lattice variant of Koldobsky's Linear Discrete Slicing Conjecture.**
There exists an absolute constant $C > 0$ such that for every dimension $n \ge 2$, every
invertible linear transformation $T \in \mathrm{GL}_n(\mathbb{R})$ defining a full-rank lattice
$\Lambda = T(\mathbb{Z}^n)$ of covolume $\det(\Lambda) = |\det(T)|$, and every compact, convex,
origin-symmetric set $K \subset \mathbb{R}^n$ whose lattice points $K \cap \Lambda$ span
$\mathbb{R}^n$, there exists a nonzero vector $y \in \mathbb{R}^n$ such that
$$|K \cap \Lambda| \le C n \left(\frac{\operatorname{vol}_n(K)}{\det(\Lambda)}\right)^{1/n}
  |K \cap y^\perp \cap \Lambda|.$$ -/
@[category research open, AMS 52]
theorem koldobsky_discrete_slicing_general_lattice :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
      ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
        Convex ℝ K → IsCompact K → (∀ x ∈ K, -x ∈ K) →
        Submodule.span ℝ (K ∩ (T '' intLattice n)) = ⊤ →
        ∃ y : EuclideanSpace ℝ (Fin n), y ≠ 0 ∧
          ((K ∩ (T '' intLattice n)).ncard : ℝ) ≤
            C * (n : ℝ) *
              (volume.real K / |LinearMap.det T.toLinearMap|) ^ ((1 : ℝ) / n) *
              ((K ∩ centralHyperplane y ∩ (T '' intLattice n)).ncard : ℝ) := by
  sorry

/-- **Linear lower bound (Alexander–Henk–Zvavitch, 2017).**
The linear order $O(n)$ in Koldobsky's discrete slicing inequality is optimal up to a constant
factor: there exists an absolute constant $c > 0$ (witnessed by the unit cross-polytope $B_1^n$
with $c = \frac{1}{2e}$) such that for every $n \ge 2$, there exists a compact, convex,
origin-symmetric set $K \subset \mathbb{R}^n$ whose integer lattice points span $\mathbb{R}^n$
satisfying
$$c n \operatorname{vol}_n(K)^{1/n} |K \cap y^\perp \cap \mathbb{Z}^n| \le |K \cap \mathbb{Z}^n|$$
for every nonzero vector $y \in \mathbb{R}^n$. -/
@[category research solved, AMS 52, formal_proof using lean4 at
  "https://github.com/MelQiao/lean-proofs/blob/1b7cfd4655aa9a2085acbb5e8294e4ac29f39e22/Koldobsky/Solution/KoldobskyLower.lean#L133"]
theorem koldobsky_discrete_slicing_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∃ (K : Set (EuclideanSpace ℝ (Fin n))),
        Convex ℝ K ∧ IsCompact K ∧ (∀ x ∈ K, -x ∈ K) ∧
        Submodule.span ℝ (K ∩ intLattice n) = ⊤ ∧
        ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 →
          c * (n : ℝ) * (volume.real K) ^ ((1 : ℝ) / n) *
            ((K ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) ≤
            ((K ∩ intLattice n).ncard : ℝ) := by
  sorry

/-- **Unconditional polynomial upper bound (Freyer–Henk, 2024).**
There exists an absolute constant $C > 0$ such that for every dimension $n \ge 2$ and every
compact, convex, origin-symmetric set $K \subset \mathbb{R}^n$ whose integer lattice points
$K \cap \mathbb{Z}^n$ span $\mathbb{R}^n$, there exists a nonzero vector $y \in \mathbb{R}^n$
such that
$$|K \cap \mathbb{Z}^n| \le C n^3 (\log n)^2 \operatorname{vol}_n(K)^{1/n}
  |K \cap y^\perp \cap \mathbb{Z}^n|.$$ -/
@[category research solved, AMS 52, formal_proof using lean4 at
  "https://github.com/MelQiao/lean-proofs/blob/1b7cfd4655aa9a2085acbb5e8294e4ac29f39e22/Koldobsky/Solution/KoldobskyUpper.lean#L1307"]
theorem koldobsky_discrete_slicing_freyer_henk :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
        Convex ℝ K → IsCompact K → (∀ x ∈ K, -x ∈ K) →
        Submodule.span ℝ (K ∩ intLattice n) = ⊤ →
        ∃ y : EuclideanSpace ℝ (Fin n), y ≠ 0 ∧
          ((K ∩ intLattice n).ncard : ℝ) ≤
            C * (n : ℝ) ^ 3 * (Real.log n) ^ 2 * (volume.real K) ^ ((1 : ℝ) / n) *
              ((K ∩ centralHyperplane y ∩ intLattice n).ncard : ℝ) := by
  sorry

end KoldobskyDiscreteSlicing
