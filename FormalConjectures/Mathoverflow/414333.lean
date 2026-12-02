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
# Mathoverflow 414333

For a finite $2$-group $P$, let $K(P)$ be the intersection of the kernels of all real-valued
irreducible complex characters of $P$. If the center $Z(P)$ is elementary abelian, is $K(P)$
necessarily abelian?

The question was posed on January 20, 2022 (noting GAP verification for $|P| \le 256$ and
equivalence to whether $K(P) / E_\infty(P)$ is abelian for every finite $2$-group $P$, where
$E_0(P) = 1$ and $E_i(P) / E_{i-1}(P) = \Phi(Z(P / E_{i-1}(P)))$) and edited on January 22, 2022,
with a comment by Geoff Robinson observing that every element of $K(P)$ has the same number of
square roots in $P$ as the identity. The answer is **no**: a $2$-twisted Heisenberg extension over
the degree-$2$ Galois rings $\mathrm{GR}(2^3, 2)$ and $\mathrm{GR}(2^4, 2)$ by $C_4 \times C_8$
yields a finite $2$-group of order $2^{25}$ with center $C_2 \times C_2$ and non-abelian $K(P)$,
and unitriangular-torus semidirect products
$U_n(\mathrm{GR}(2^s, 2)) \rtimes (C_{2^{s-1}})^{n-1}$ yield finite $2$-groups with center
$C_2 \times C_2$ whose real-character kernels attain arbitrarily large derived length and
nilpotency class.

*Reference:* [mathoverflow/414333](https://mathoverflow.net/questions/414333) asked by
[*Tom Wilde*](https://mathoverflow.net/users/313687/tom-wilde)
-/

@[expose] public section

namespace Mathoverflow414333

/-- The intersection of the kernels of the real-valued irreducible complex characters of `P`,
modeled via simple objects of `FDRep ℂ P` whose character has vanishing imaginary part. -/
def realKernel (P : Type) [Group P] [Fintype P] : Set P :=
  {g | ∀ V : FDRep ℂ P, CategoryTheory.Simple V →
    (∀ h : P, (V.character h).im = 0) → V.ρ g = 1}

/-- `realKernel P` packaged as a subgroup of `P`. -/
def realKernelSubgroup (P : Type) [Group P] [Fintype P] : Subgroup P where
  carrier := realKernel P
  one_mem' _ _ _ := map_one _
  mul_mem' {x y} hx hy V hS hR := by rw [map_mul, hx V hS hR, hy V hS hR, one_mul]
  inv_mem' {x} hx V hS hR := by
    calc V.ρ x⁻¹ = V.ρ x⁻¹ * 1 := (mul_one _).symm
      _ = V.ρ x⁻¹ * V.ρ x := by rw [hx V hS hR]
      _ = V.ρ (x⁻¹ * x) := (map_mul V.ρ x⁻¹ x).symm
      _ = 1 := by rw [inv_mul_cancel, map_one]

set_option linter.style.formal_proof_palomar false in
/--
Not every finite `2`-group `P` with elementary abelian center (`∀ z ∈ Subgroup.center P, z ^ 2 = 1`)
has abelian real-character kernel `realKernel P`, answering
[mathoverflow/414333](https://mathoverflow.net/questions/414333) in the negative.
-/
@[category research solved, question, AMS 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-414333/blob/9b9b2b22845b2e2707ba2e748cc8169cc54a4514/Mathoverflow414333.lean#L2203"]
theorem mathoverflow_414333 :
    ¬ ∀ (P : Type) [Group P] [Fintype P], IsPGroup 2 P →
      (∀ z ∈ Subgroup.center P, z ^ 2 = 1) →
      ∀ x ∈ realKernel P, ∀ y ∈ realKernel P, x * y = y * x := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Explicit finite counterexample of order `2 ^ 25 = 33,554,432` to
[mathoverflow/414333](https://mathoverflow.net/questions/414333): there exists a finite `2`-group
`P` of cardinality `2 ^ 25` with elementary abelian center admitting non-commuting elements in
`realKernel P`.
-/
@[category research solved, AMS 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-414333/blob/9b9b2b22845b2e2707ba2e748cc8169cc54a4514/Mathoverflow414333.lean#L2051"]
theorem mathoverflow_414333.variants.exists_counterexample_card_two_pow_25 :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P),
      Fintype.card P = 2 ^ 25 ∧
      IsPGroup 2 P ∧
      (∀ z ∈ Subgroup.center P, z ^ 2 = 1) ∧
      ∃ x ∈ realKernel P, ∃ y ∈ realKernel P, x * y ≠ y * x := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Unbounded derived-length strengthening for
[mathoverflow/414333](https://mathoverflow.net/questions/414333): for every `d : ℕ`, there exists a
finite `2`-group `P` with elementary abelian center such that the `d`-th derived subgroup of
`realKernelSubgroup P` is nontrivial.
-/
@[category research solved, AMS 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-414333/blob/9b9b2b22845b2e2707ba2e748cc8169cc54a4514/Mathoverflow414333.lean#L2067"]
theorem mathoverflow_414333.variants.exists_realKernel_derivedSeries_ne_bot (d : ℕ) :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P),
      IsPGroup 2 P ∧
      (∀ z ∈ Subgroup.center P, z ^ 2 = 1) ∧
      derivedSeries (realKernelSubgroup P) d ≠ ⊥ := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Unbounded nilpotency-class corollary for
[mathoverflow/414333](https://mathoverflow.net/questions/414333): for every `c : ℕ`, there exists a
finite `2`-group `P` with elementary abelian center such that the `c`-th lower central series term
of `realKernelSubgroup P` is nontrivial.
-/
@[category research solved, AMS 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-414333/blob/9b9b2b22845b2e2707ba2e748cc8169cc54a4514/Mathoverflow414333.lean#L2192"]
theorem mathoverflow_414333.variants.exists_realKernel_lowerCentralSeries_ne_bot (c : ℕ) :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P),
      IsPGroup 2 P ∧
      (∀ z ∈ Subgroup.center P, z ^ 2 = 1) ∧
      Subgroup.lowerCentralSeries (⊤ : Subgroup (realKernelSubgroup P)) c ≠ ⊥ := by
  sorry

end Mathoverflow414333
