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
public import FormalConjectures.Wikipedia.SatoTateConjecture

/-!
# Mathoverflow 439985: Elliptic analogue of primes of the form $x^2 + 1$

Landau's problem asks whether there are infinitely many primes of the form $x^2 + 1$, that is,
primes $p$ for which the multiplicative group of $\mathbb{F}_p$ has square order. The elliptic
analogue asks, for a non-CM elliptic curve $E$ over $\mathbb{Q}$, whether
$\#E(\mathbb{F}_p)$ is a square for infinitely many primes $p$ of good reduction.

Every elliptic curve over $\mathbb{Q}$ admits an integral Weierstrass model. The non-CM
condition uses the classification of rational CM $j$-invariants recorded in
`SatoTateConjecture.HasCM`.

*References:*
- [mathoverflow/439985](https://mathoverflow.net/questions/439985).
- Asked by [*Marty*](https://mathoverflow.net/users/3545/marty).
-/

@[expose] public section

namespace Mathoverflow439985

/-- The number of points, including the point at infinity, of the reduction modulo $p$ of an
integral Weierstrass equation. -/
noncomputable def pointCount (W : WeierstrassCurve ℤ) (p : ℕ) : ℕ :=
  Nat.card {xy : ZMod p × ZMod p |
    xy.2 ^ 2 + (W.a₁ : ZMod p) * xy.1 * xy.2 + (W.a₃ : ZMod p) * xy.2 =
      xy.1 ^ 3 + (W.a₂ : ZMod p) * xy.1 ^ 2 + (W.a₄ : ZMod p) * xy.1 + (W.a₆ : ZMod p)} + 1

/-- For every elliptic curve over $\mathbb{Q}$ without complex multiplication, given by an
integral Weierstrass model $W$, are there infinitely many primes $p$ of good reduction such that
$\#E(\mathbb{F}_p)$ is a square? -/
@[category research open, question, AMS 11 14]
theorem mathoverflow_439985 :
    ∀ (W : WeierstrassCurve ℤ) [(W.map (Int.castRingHom ℚ)).IsElliptic],
      ¬ SatoTateConjecture.HasCM (W.map (Int.castRingHom ℚ)) →
        {p : ℕ | p.Prime ∧ ¬ (p : ℤ) ∣ W.Δ ∧ IsSquare (pointCount W p)}.Infinite := by
  sorry

end Mathoverflow439985
