/-
Copyright 2027 The Formal Conjectures Authors.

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
# Multiple covering codes

Aida Abiad, Denis S. Krotov and Harper Reijnders,
*Improved bounds for multiple covering codes via parity and spectral methods*.

*Reference:* [arXiv:2612.49172v1, Section 8](https://arxiv.org/pdf/2612.49172v1#page=31).
-/

@[expose] public section

namespace Arxiv.«2612.49172»

open Finset

/-- Twice the number of edges from $x$ to $S$ in the ball-intersection multigraph.
The graph has no loops. -/
def twiceDegree {n q : ℕ} (x : Fin n → Fin q) (S : Finset (Fin n → Fin q)) : ℕ :=
  let B (z : Fin n → Fin q) := univ.filter fun y => hammingDist z y ≤ 1
  ∑ z ∈ S.erase x, #(B x ∩ B z)

/-- The two nonempty colour classes have quotient matrix (23), in the order $C,P$.
We double all four entries to avoid division. -/
def hasColoring (q n μ L δ : ℕ) : Prop :=
  let ν := L - μ
  ∃ C : Finset (Fin n → Fin q), C.Nonempty ∧ Cᶜ.Nonempty ∧
    (∀ x ∈ C, twiceDegree x C = L * (μ - 1) + δ^2 + 1 ∧
      twiceDegree x Cᶜ + δ^2 + 1 = L * ν) ∧
    (∀ x ∈ Cᶜ, twiceDegree x C = μ * L + 1 ∧
      twiceDegree x Cᶜ + 1 = L * (ν - 1))

/-- The parameter triples admitting the prescribed perfect colouring. -/
def perfect_colorings.answer : Set (ℕ × ℕ × ℕ) := sorry

/--
Section 8, first question. For even $q,n$ and odd $\mu$, determine which triples
$(q,n,\mu)$ satisfying the divisibility test of Corollary 11 admit the perfect
two-colouring of Theorem 10. The test is $q^{j_0-1}\mid |P|$, where $j_0$ is the
first minimiser in (1). We clear the denominator in the forced value of $|P|$.
-/
@[category research open, question value, AMS 5 94]
theorem perfect_colorings :
    {p : ℕ × ℕ × ℕ |
      let (q, n, μ) := p
      let L := 1 + n * (q - 1)
      let gap := fun j => Nat.dist L (q * j)
      2 ≤ q ∧ 2 ≤ n ∧ Even q ∧ Even n ∧ 1 ≤ μ ∧ μ < L ∧ Odd μ ∧
      ∃ j₀ ≤ n, (∀ j ≤ n, gap j₀ ≤ gap j) ∧ (∀ j < j₀, gap j₀ < gap j) ∧
        (L^2 - gap j₀ ^ 2) * q^(j₀ - 1) ∣ q^n * (L * (L - μ) - gap j₀ ^ 2 - 1) ∧
        hasColoring q n μ L (gap j₀)} = perfect_colorings.answer := by
  sorry

noncomputable section

/-- Coefficient of $z^j$ in $(1+(q-1)z)^{n-i}(1-z)^i$ from (32). -/
def krawtchouk (q n j i : ℕ) : ℝ :=
  ∑ k ∈ range (j + 1), (-1 : ℝ)^k * i.choose k *
    (n - i).choose (j - k) * (q - 1 : ℝ)^(j - k)

/-- Constraints (35) and, when applicable, (36). Only coordinates $0,\ldots,n$
are used. In particular there is no sign condition on $D_i$ for $i \ge 3$. -/
def relaxed (q n ν : ℕ) (D : ℕ → ℝ) : Prop :=
  let d := n * (q - 1)
  let r := d % q
  let a := (q : ℝ) - 1 - 2 * r
  let η := a + r * ((q : ℝ) - r)
  1 ≤ D 0 ∧ 0 ≤ D 1 ∧ 0 ≤ D 2 ∧ D 0 + D 1 ≤ ν ∧
    d * D 0 + (q - 1 : ℝ) * D 1 + 2 * D 2 ≤ d * (ν : ℝ) ∧
    (∀ j ∈ Icc 1 n, 0 ≤ ∑ i ∈ range (n + 1), D i * krawtchouk q n j i) ∧
    (0 ≤ a → Even q → Even n → Even ν →
      ((d : ℝ) - r * ((q : ℝ) - r)) * D 0 + 2 * ((q : ℝ) - r - 1) * D 1 + 2 * D 2 ≤
        (d + a) * ν - η - 1)

/-- The parameter triples at which the two optima agree. -/
def equal_optima.answer : Set (ℕ × ℕ × ℕ) := sorry

/--
Section 8, second question. Determine all triples $(q,n,\nu)$ in the range (40)
for which the full and relaxed distance-distribution LPs have the same optimum.
Equivalently, a feasible vector for the full LP attains the relaxed maximum of $H_0$.
-/
@[category research open, question value, AMS 5 90 94]
theorem equal_optima :
    {p : ℕ × ℕ × ℕ |
      let (q, n, ν) := p
      let d := n * (q - 1)
      let r := d % q
      2 ≤ q ∧ 2 ≤ n ∧ 1 ≤ ν ∧ ν ≤ d ∧ (2 * r ≤ q - 1 ∨ ν ≤ q - r) ∧
      ∃ D : ℕ → ℝ, relaxed q n ν D ∧ (∀ i ∈ Icc 3 n, 0 ≤ D i) ∧
        ∀ E : ℕ → ℝ, relaxed q n ν E →
          ∑ i ∈ range (n + 1), E i ≤ ∑ i ∈ range (n + 1), D i} = equal_optima.answer := by
  sorry

end

end Arxiv.«2612.49172»
