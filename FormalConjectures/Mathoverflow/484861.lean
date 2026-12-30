/-
Copyright 2025 The Formal Conjectures Authors.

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
# Rational points on the Fermat quintic surface

*Reference:* [mathoverflow/484861](https://mathoverflow.net/questions/484861)
asked by user [*Joseph Harrison*](https://mathoverflow.net/users/533352/joseph-harrison)

The Fermat quintic surface $V : X_0^5 + X_1^5 + X_2^5 + X_3^5 = 0$ in $\mathbb{P}^3$ is a smooth
surface of general type. Hindry and Silverman [HS00, §F.5.2] record that it is not known whether
$V$ satisfies the Bombieri–Lang conjecture, i.e. whether $V$ has only finitely many rational
points outside its rational and elliptic curves. The question asks whether this is now known,
and also asks about the surfaces $X_0^d + X_1^d = X_2^d + X_3^d$ for $d \geq 6$. In the comments,
J. Silverman notes that, to his knowledge, Bombieri–Lang is not known for these surfaces over
$\mathbb{Q}$ (it would follow from a suitable $abcd$-conjecture).

We state the weak Bombieri–Lang conjecture for $V$: the rational points are not Zariski dense.
This implies the formulation of the question. The Zariski closure of $V(\mathbb{Q})$ is then a
proper closed subset of $V$, i.e. a finite union of curves and points, and by Faltings' theorem
each component curve of geometric genus at least $2$ has only finitely many rational points. So
all but finitely many rational points lie on finitely many curves of geometric genus $0$ or $1$,
hence on rational or elliptic curves. We do not claim the converse: deducing non-density from
the formulation of the question would need the union of the rational and elliptic curves of $V$
to lie in a proper closed subset (or finitely many of them to suffice), and we know of no such
result for $V$.

Concretely, a rational point of $\mathbb{P}^3$ is represented by a nonzero vector in
$\mathbb{Q}^4$, and non-density means that some homogeneous $g \in \mathbb{Q}[X_0, \dots, X_3]$
vanishes at all rational points of the surface $f = 0$ without vanishing on the whole surface
over $\overline{\mathbb{Q}}$. As $f$ defines a smooth, hence geometrically irreducible, surface,
the latter condition is $f \nmid g$ by the Nullstellensatz. Requiring $g$ to have rational
coefficients and to be homogeneous loses no generality.

The surface $V$ contains exactly $3 \cdot 5^2 = 75$ lines [SSvL10]; three of them are defined
over $\mathbb{Q}$, e.g. $X_0 = -X_1$, $X_2 = -X_3$. We know of no rational point of $V$ off these
three lines (points with a zero coordinate lie on them, by Fermat's Last Theorem for exponent $5$), and a
search of all integer points with $|X_i| \leq 600$ finds no others; the same holds for
$X_0^d + X_1^d = X_2^d + X_3^d$, $d = 6$, and (with $|X_i| \le 200$) for $7 \leq d \leq 10$.

A general hypersurface version of the conjecture is in
[formal-conjectures PR 5314](https://github.com/google-deepmind/formal-conjectures/pull/5314).

*References:*
- [HS00] M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Graduate Texts
  in Mathematics 201, Springer, 2000, §F.5.2. https://doi.org/10.1007/978-1-4612-1210-2
- [SSvL10] M. Schütt, T. Shioda and R. van Luijk, *Lines on Fermat surfaces*, J. Number Theory
  130 (2010), 1939–1963. https://doi.org/10.1016/j.jnt.2010.01.008
- [Wikipedia](https://en.wikipedia.org/wiki/Bombieri%E2%80%93Lang_conjecture)
-/

@[expose] public section

namespace Mathoverflow484861

open MvPolynomial

/-- The Fermat quintic form $X_0^5 + X_1^5 + X_2^5 + X_3^5$ over $\mathbb{Q}$. -/
noncomputable def fermatQuintic : MvPolynomial (Fin 4) ℚ :=
  X 0 ^ 5 + X 1 ^ 5 + X 2 ^ 5 + X 3 ^ 5

/-- The form $X_0^d + X_1^d - X_2^d - X_3^d$ over $\mathbb{Q}$. -/
noncomputable def equalSums (d : ℕ) : MvPolynomial (Fin 4) ℚ :=
  X 0 ^ d + X 1 ^ d - X 2 ^ d - X 3 ^ d

/-- The rational points of the projective surface $f = 0$ in $\mathbb{P}^3$, each represented by
all of its nonzero vectors in $\mathbb{Q}^4$. -/
def RatPoints (f : MvPolynomial (Fin 4) ℚ) : Set (Fin 4 → ℚ) :=
  {x | x ≠ 0 ∧ eval x f = 0}

/-- The rational points of the surface $f = 0$ are not Zariski dense in it: some homogeneous
rational polynomial not divisible by $f$ vanishes at all of them. (For $f$ defining a
geometrically irreducible surface, $f \nmid g$ says that $g$ does not vanish on the whole
surface.) -/
def RatPointsNotDense (f : MvPolynomial (Fin 4) ℚ) : Prop :=
  ∃ g : MvPolynomial (Fin 4) ℚ, (∃ e : ℕ, g.IsHomogeneous e) ∧ ¬ f ∣ g ∧
    ∀ x ∈ RatPoints f, eval x g = 0

@[category test, AMS 11 14]
theorem mem_ratPoints_fermatQuintic : ![1, -1, 0, 0] ∈ RatPoints fermatQuintic := by
  refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
  simp [fermatQuintic]
  norm_num

@[category test, AMS 11 14]
theorem mem_ratPoints_equalSums (d : ℕ) : ![1, 0, 1, 0] ∈ RatPoints (equalSums d) := by
  refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
  simp [equalSums]

/-- **Weak Bombieri–Lang for the Fermat quintic surface.** The rational points of
$X_0^5 + X_1^5 + X_2^5 + X_3^5 = 0$ are not Zariski dense; equivalently, all but finitely many of
them lie on finitely many curves of geometric genus $0$ or $1$. -/
@[category research solved, AMS 11 14]
theorem fermat_quintic_ratPoints_not_dense : RatPointsNotDense fermatQuintic := by
  sorry

/-- **Weak Bombieri–Lang for $X_0^d + X_1^d = X_2^d + X_3^d$, $d \geq 6$.** The rational points of
this surface (smooth, of general type) are not Zariski dense. For odd $d$ the surface is
isomorphic to a Fermat surface via $X_2 \mapsto -X_2$, $X_3 \mapsto -X_3$. -/
@[category research solved, AMS 11 14]
theorem fermat_quintic_ratPoints_not_dense.variants.equalSums (d : ℕ) (hd : 6 ≤ d) :
    RatPointsNotDense (equalSums d) := by
  sorry

end Mathoverflow484861
