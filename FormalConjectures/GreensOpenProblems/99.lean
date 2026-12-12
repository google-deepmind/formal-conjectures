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
# Ben Green's Open Problem 99

*References:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.99)
- [Gr] Green, B. J., *Quadratic forms in 8 prime variables*. To appear in GAFA.
- [CM14] Cook, B. and Magyar, Á., *Diophantine equations in the primes*.
  Invent. Math. 198 (2014), no. 3, 701--737.
- [BP17] Browning, T. and Prendiville, S., *A transference approach to a Roth-type theorem in the
  squares*. Int. Math. Res. Not. IMRN (2017), no. 7, 2219--2248.
-/

@[expose] public section

open Filter Finset Real
open scoped Finset

namespace Green99

/-- The number of solutions of $F(x) = 0$ with every coordinate $x_i$ in the set `S`. -/
def solCount {n : ℕ} (F : (Fin n → ℤ) → ℤ) (S : Finset ℤ) : ℕ :=
  #{x ∈ Fintype.piFinset fun _ : Fin n ↦ S | F x = 0}

/-- The density $\alpha = |A| / X$ of `A` in $[X] = \{1, \dots, X\}$. -/
noncomputable def density (A : Finset ℤ) (X : ℕ) : ℝ := #A / X

/--
`A` does not correlate with progressions, at level `δ`: for every arithmetic progression
$P \subseteq [X]$ we have $|\sum_{x \in P} (1_A(x) - \alpha)| \le \delta X$, where $\alpha$ is
the density of `A` in $[X]$.
-/
def ProgressionUniform (A : Finset ℤ) (X : ℕ) (δ : ℝ) : Prop :=
  ∀ (a d : ℤ) (L : ℕ), 0 < d →
    let P := (range L).image fun i : ℕ ↦ a + d * i
    P ⊆ Icc 1 (X : ℤ) → |(#(A ∩ P) : ℝ) - density A X * #P| ≤ δ * X

/--
`A` has no large Fourier coefficients, at level `δ`: for every $\theta \in \mathbb{R}$ we have
$|\sum_{x \le X} (1_A(x) - \alpha) e(\theta x)| \le \delta X$, where $\alpha$ is the density of
`A` in $[X]$ and $e(t) = e^{2 \pi i t}$.
-/
def FourierUniform (A : Finset ℤ) (X : ℕ) (δ : ℝ) : Prop :=
  ∀ θ : ℝ, ‖∑ x ∈ Icc 1 (X : ℤ), ((if x ∈ A then 1 else 0) - (density A X : ℂ)) *
    Complex.exp (2 * π * Complex.I * θ * x)‖ ≤ δ * X

/--
`Controls F e U`: the uniformity condition `U` makes the number of solutions of $F(x) = 0$ in
$A^n$ roughly $\alpha^n$ times the number in $[X]^n$, where $\alpha = |A|/X$ stays in a fixed
compact subinterval $[\eta, 1 - \eta]$ of $(0, 1)$ and $X$ is large. The error is $o(X^e)$, where
$X^e$ is the expected order of the number of solutions in $[X]^n$.
-/
def Controls {n : ℕ} (F : (Fin n → ℤ) → ℤ) (e : ℕ) (U : Finset ℤ → ℕ → ℝ → Prop) : Prop :=
  ∀ η > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∀ A ⊆ Icc 1 (X : ℤ),
    η ≤ density A X → density A X ≤ 1 - η → U A X δ →
    |(solCount F A : ℝ) - density A X ^ n * solCount F (Icc 1 (X : ℤ))| ≤ ε * X ^ e

/-- The monomials of degree at most $2$ in $n$ variables: they index the coefficients of a
polynomial of degree at most $2$. -/
abbrev QuadMonomial (n : ℕ) := {m : Fin n →₀ ℕ // m.degree ≤ 2}

/--
`GenericQuadraticControl n`: for generic polynomials $F \in \mathbb{Z}[x_1, \dots, x_n]$ of
degree $2$, non-correlation with progressions (`ProgressionUniform`) suffices. Here generic means
that the coefficient vector of $F$ lies outside the zero set of a fixed nonzero polynomial `G`.
This is the interpretation that [Gr24] "mostly [has] in mind": $F$ "whose coefficients lie
outside some positive codimension algebraic set". The set of allowed `F` does not depend on `A`.
We quantify over $F$ of total degree at most $2$; a generic such $F$ has degree exactly $2$.

The constant $C$ of the equation $F(x) = C$ in [Gr24] is absorbed into the constant term of $F$.
The error is $o(X^{n-2})$, the order of the number of solutions in $[X]^n$ for a generic
indefinite $F$.
-/
def GenericQuadraticControl (n : ℕ) : Prop :=
  ∃ G : MvPolynomial (QuadMonomial n) ℂ, G ≠ 0 ∧
    ∀ F : MvPolynomial (Fin n) ℤ, F.totalDegree ≤ 2 →
      MvPolynomial.eval (fun m : QuadMonomial n ↦ ((F.coeff m.1 : ℤ) : ℂ)) G ≠ 0 →
      Controls (fun x ↦ MvPolynomial.eval x F) (n - 2) ProgressionUniform

/--
Estimate the number of solutions of a polynomial equation $F(x_1, \dots, x_n) = C$ with all
$x_i$ in a set $A \subset [X]$. What conditions on $A$ ensure that this number is roughly
$\alpha^n$ times the number of solutions in $[X]^n$, where $\alpha = |A|/X \in (0, 1)$ is fixed
and $X$ is large? Item (i) of [Gr24] asks: what can be said when $\deg F = 2$ and $n = 7$, at
least in the generic case?

The comments on item (i) in [Gr24] say: "in the case $n = 8$ it should probably follow using the
methods of [Gr] that in the generic case it is enough for $A$ not to correlate with progressions
[...] but it seems hard to reduce the number of variables to 7"
(see `green_99.variants.eight_variables`). We record item (i) as the question whether this
condition suffices for $n = 7$, in the generic case.
-/
@[category research open, question, AMS 5 11]
theorem green_99 : GenericQuadraticControl 7 := by
  sorry

/--
For $n = 8$ variables, [Gr24] writes that "it should probably follow using the methods of [Gr]
that in the generic case it is enough for $A$ not to correlate with progressions".
-/
@[category research open, AMS 5 11]
theorem green_99.variants.eight_variables : GenericQuadraticControl 8 := by
  sorry

/--
[Gr24] guesses "that in the generic case $n = 5$ (or perhaps even fewer) variables should suffice
for such a statement", that is, non-correlation with progressions suffices for generic quadratic
$F$ in $5$ variables.
-/
@[category research open, AMS 5 11]
theorem green_99.variants.five_variables : GenericQuadraticControl 5 := by
  sorry

/--
The linear case, recalled in [Gr24]: when $F$ is linear and $n \ge 3$, it suffices that $A$ has
no large Fourier coefficients, that is, $X^{-1} \sum_{x \le X} (1_A(x) - \alpha) e(\theta x) =
o(1)$ uniformly in $\theta$. We take $F(x) = c_1 x_1 + \dots + c_n x_n - C$ with fixed nonzero
integer coefficients; the number of solutions in $[X]^n$ is then $O(X^{n-1})$. The coefficients
must be nonzero: for $F(x) = x_1 - x_2$ with $n = 3$ there are about $\alpha^2 X^2$ solutions in
$A^3$, not $\alpha^3 X^2$.
-/
@[category research solved, AMS 5 11]
theorem green_99.variants.linear (n : ℕ) (hn : 3 ≤ n) (c : Fin n → ℤ) (hc : ∀ i, c i ≠ 0)
    (C : ℤ) : Controls (fun x ↦ ∑ i, c i * x i - C) (n - 1) FourierUniform := by
  sorry

/-- No point has all its coordinates in the empty set, as soon as there is a coordinate. -/
@[category test, AMS 5 11]
theorem solCount_empty {n : ℕ} (F : (Fin (n + 1) → ℤ) → ℤ) : solCount F ∅ = 0 := by
  simp [solCount]

-- TODO: [Gr24, Problem 99 (ii)] asks for the least $n$ for which "one can say something" when
-- $\deg F = 3$, in the generic case, and (iii) asks about specific cases such as
-- $F = x_1^2 + x_2^2 + x_3^2 + x_4^2$, where one would need $A$ to have no large quadratic
-- Fourier coefficients. Both are open-ended and are not formalised here.

end Green99
