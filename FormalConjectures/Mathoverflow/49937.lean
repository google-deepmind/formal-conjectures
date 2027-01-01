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
# Mathoverflow 49937: Fake CM elliptic curves

Suppose $E/\mathbb{Q}$ is an elliptic curve with conductor $N < k^3$ for some large positive
$k$, and $a_p = 0$ for every prime $p \equiv -1 \pmod{4}$ with $k/3 < p < k$. Can one prove
unconditionally that $E$ has complex multiplication?

The conclusion follows from work of Serre under GRH, or of Elkies under a hypothesis similar
to Szpiro's conjecture, since otherwise there would be too many supersingular primes. It does
not appear to follow from Serre's argument without additional hypotheses.

Mathlib has no conductor of an elliptic curve. By modularity, the conductor is the least
level of a normalized weight $2$ eigenform whose Fourier coefficients agree with $a_p(E)$ at
primes of good reduction, so that least level is used here. The coefficient $a_p(E)$ is the
point-counting trace $p - \#E(\mathbb{F}_p)$, as in the modularity statement of this
repository. Since this count depends on the chosen Weierstrass equation, the statement is
restricted to global minimal integral models, for which it gives the usual $a_p(E)$ at every
prime. Complex multiplication over $\mathbb{Q}$ is detected by the thirteen rational CM
$j$-invariants.

*References:*
- [mathoverflow/49937](https://mathoverflow.net/questions/49937).
-/

@[expose] public section

namespace Mathoverflow49937

open Complex CongruenceSubgroup ModularFormClass UpperHalfPlane
open scoped Real ModularForm

/-- The $n$-th Fourier coefficient of a cusp form. -/
noncomputable def modularFormAn (n : ℕ) {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) : ℂ :=
  (qExpansion 1 f).coeff n

/-- Reduction of a rational modulo $p$. -/
def ratRed (q : ℚ) (p : ℕ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

/-- Affine points of $E$ over $\mathbb{Z}/n\mathbb{Z}$. -/
def setOfPointsModN (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) :=
  {P : ZMod n × ZMod n |
    let ⟨x, y⟩ := P
    y ^ 2 + ratRed E.a₁ n * x * y + ratRed E.a₃ n * y =
      x ^ 3 + ratRed E.a₂ n * x ^ 2 + ratRed E.a₄ n * x + ratRed E.a₆ n}

instance (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ+) :
    Fintype (setOfPointsModN E p) := by
  rw [setOfPointsModN]
  apply Subtype.fintype _

/-- $a_p(E) = p - \#E(\mathbb{F}_p)$, counting affine points. -/
noncomputable def ap (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) : ℤ :=
  (p : ℤ) - Cardinal.toNat (Cardinal.mk (setOfPointsModN E p))

/-- A normalized eigenform of weight $2$ and level $N$. -/
def IsNormalisedEigenform {N : ℕ} (f : CuspForm (Gamma0 N) 2) : Prop :=
  modularFormAn 1 f = 1 ∧
  (∀ m n : ℕ, m.Coprime n →
    modularFormAn (m * n) f = modularFormAn m f * modularFormAn n f) ∧
  (∀ p r : ℕ, p.Prime → 2 ≤ r → (N : ZMod p) ≠ 0 →
    modularFormAn (p ^ r) f =
      modularFormAn p f * modularFormAn (p ^ (r - 1)) f -
        p * modularFormAn (p ^ (r - 2)) f) ∧
  ∀ p r : ℕ, p.Prime → 2 ≤ r → (N : ZMod p) = 0 →
    modularFormAn (p ^ r) f = modularFormAn p f ^ r

/-- $N$ is a modular level attached to $E$. -/
def IsModularLevel (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) : Prop :=
  0 < N ∧ ∃ f : CuspForm (Gamma0 N) 2, IsNormalisedEigenform f ∧
    ∀ p : ℕ, p.Prime → (N : ZMod p) ≠ 0 → modularFormAn p f = ap E p

/-- The conductor, as the least modular level attached to $E$. -/
noncomputable def conductor (E : WeierstrassCurve ℚ) [E.IsElliptic] : ℕ :=
  sInf {N : ℕ | IsModularLevel E N}

/-- The thirteen rational CM $j$-invariants. -/
def cmJInvariants : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736,
    -12288000, 16581375, -884736000, -147197952000, -262537412640768000}

/-- $E/\mathbb{Q}$ has CM if its $j$-invariant is a rational CM $j$-invariant. -/
def HasCM (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  E.j ∈ cmJInvariants

/--
$E$ is a global minimal integral Weierstrass model: it has integer coefficients, and the
absolute value of its discriminant is minimal among all integral Weierstrass models that are
isomorphic to it over $\mathbb{Q}$.
-/
def IsGlobalMinimalIntegralModel (E : WeierstrassCurve ℚ) : Prop :=
  WeierstrassCurve.IsIntegral ℤ E ∧
    ∀ C : WeierstrassCurve.VariableChange ℚ, WeierstrassCurve.IsIntegral ℤ (C • E) →
      |E.Δ| ≤ |(C • E).Δ|

/--
Is there a bound $K$ such that every elliptic curve $E/\mathbb{Q}$, given by a global minimal
integral Weierstrass model, has complex multiplication
whenever, for some $k \geq K$, the conductor $N$ of $E$ satisfies $N < k^3$ and
$a_p(E) = 0$ for every prime $p \equiv -1 \pmod{4}$ with $k/3 < p < k$?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_49937 :
    ∃ K : ℝ, ∀ k : ℝ, K ≤ k →
      ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], IsGlobalMinimalIntegralModel E →
        (conductor E : ℝ) < k ^ 3 →
        (∀ p : ℕ, p.Prime → p % 4 = 3 → k / 3 < p → (p : ℝ) < k → ap E p = 0) →
        HasCM E := by
  sorry

end Mathoverflow49937
