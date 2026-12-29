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
# Simultaneous reductions of elliptic curves with the same number of points

*Reference:* [mathoverflow/394457](https://mathoverflow.net/questions/394457)
asked by user [*Watson*](https://mathoverflow.net/users/84923/watson)

Every elliptic curve over $\mathbb{Q}$ has a short Weierstrass model $y^2 = x^3 + Ax + B$ with
$A, B \in \mathbb{Z}$, $4A^3 + 27B^2 \neq 0$, and no prime $\ell$ with $\ell^4 \mid A$ and
$\ell^6 \mid B$; such a model is minimal at every prime $p \geq 5$. For such a model and a prime
$p \geq 5$, the curve has good reduction at $p$ iff $p \nmid 4A^3 + 27B^2$. Both curves have one
point at infinity, so $|E(\mathbb{F}_p)| = |E'(\mathbb{F}_p)|$ iff their affine point counts agree.
-/

@[expose] public section

namespace Mathoverflow394457

/-- The number of affine points of $y^2 = x^3 + Ax + B$ over $\mathbb{Z}/p$. -/
def affineCount (p : ℕ) (A B : ℤ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter fun xy : ℕ × ℕ =>
    (xy.2 : ZMod p) ^ 2 = (xy.1 : ZMod p) ^ 3 + (A : ZMod p) * (xy.1 : ZMod p) + (B : ZMod p)).card

/-- $(A, B)$ is a short Weierstrass model of an elliptic curve over $\mathbb{Q}$ that is minimal at
every prime $p \geq 5$. -/
def IsMinimalShortModel (A B : ℤ) : Prop :=
  4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧ ∀ ℓ : ℕ, ℓ.Prime → ¬ ((ℓ : ℤ) ^ 4 ∣ A ∧ (ℓ : ℤ) ^ 6 ∣ B)

/-- $y^2 = x^3 + 1$ has $5$ affine points over $\mathbb{F}_5$. -/
@[category test, AMS 11]
theorem affineCount_five : affineCount 5 0 1 = 5 := by decide

/--
Let $E, E'$ be elliptic curves over $\mathbb{Q}$. Is there a prime $p \geq 5$ of good reduction for
both $E$ and $E'$ such that $|E(\mathbb{F}_p)| = |E'(\mathbb{F}_p)|$?
-/
@[category research open, question, AMS 11 14]
theorem exists_prime_card_eq :
    ∀ A B A' B' : ℤ, IsMinimalShortModel A B → IsMinimalShortModel A' B' →
      ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
        ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧ ¬ (p : ℤ) ∣ 4 * A' ^ 3 + 27 * B' ^ 2 ∧
        affineCount p A B = affineCount p A' B' := by
  sorry

end Mathoverflow394457
