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
# Erdős Problem 41

*References:*
- [erdosproblems.com/41](https://www.erdosproblems.com/41)
- [Na89] Nash, John C. M., *On $B_4$-sequences*. Canad. Math. Bull. (1989), 446--449.
- [Ch93] Chen, Sheng, *On Sidon sequences of even orders*. Acta Arith. (1993), 325--330.
- [Ch96b] Chen, Sheng, *A note on $B_{2k}$ sequences*. J. Number Theory (1996), 1--3.
-/

@[expose] public section

open Filter Set

namespace Erdos41
variable {α : Type} [AddCommMonoid α]

/--
`NtupleCondition A n` says that the sum of `n` elements of `A` determines the summands,
counted with multiplicity and up to permutation.

Multisets allow a summand to occur more than once, while multiset equality identifies precisely the
trivial coincidences obtained by reordering the summands.
-/
def NtupleCondition (A : Set α) (n : ℕ) : Prop :=
  ∀ I J : Multiset α,
    (∀ i ∈ I, i ∈ A) →
    (∀ j ∈ J, j ∈ A) →
    I.card = n →
    J.card = n →
    I.sum = J.sum →
    I = J

/--
Let $A \subset \mathbb{N}$ be an infinite set such that the triple sums $a+b+c$ are all distinct
for $a,b,c \in A$ (aside from the trivial coincidences). Is it true that
$$\liminf_{N \to \infty} \frac{\lvert A \cap \{1,\ldots,N\}\rvert}{N^{1/3}}=0?$$
-/
@[category research open, AMS 11]
theorem erdos_41 (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0 := by
  sorry

/--
Erdős proved that if the pairwise sums $a+b$ are all distinct aside from the trivial
coincidences, then
$$\liminf_{N \to \infty} \frac{\lvert A \cap \{1,\ldots,N\}\rvert}{N^{1/2}}=0.$$
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000008"]
theorem erdos_41.variants.pairwise (A : Set ℕ) (hA₂ : NtupleCondition A 2) (hA : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ).sqrt) = 0 := by
  sorry

/--
Let $k \geq 1$. If $A \subset \mathbb{N}$ is an infinite set such that the sums of $2k$ elements
of $A$ are all distinct aside from the trivial coincidences, then
$$\liminf_{N \to \infty} \frac{\lvert A \cap \{1,\ldots,N\}\rvert}{N^{1/(2k)}}=0.$$

This was proved for $2k = 4$ by Nash [Na89] and for all even $2k$ by Chen [Ch93] [Ch96b].
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000127&version=1"]
theorem erdos_41.variants.even (k : ℕ) (hk : 1 ≤ k) (A : Set ℕ)
    (hA : NtupleCondition A (2 * k)) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ) ^ (1 / (2 * k : ℝ))) = 0 := by
  sorry

/--
For every infinite $B_3$ set $A \subseteq \mathbb{N}$,
$$\liminf_{N \to \infty} \frac{\lvert A \cap \{1, \ldots, N\}\rvert}{N^{1/3}} < \frac{53}{46}.$$

See Theorem 2 of the companion paper
[doi:10.5281/zenodo.25465347](https://doi.org/10.5281/zenodo.25465347).
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000017"]
theorem erdos_41.variants.liminf_lt_53_div_46 (A : Set ℕ)
    (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N ↦ ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)) <
      53 / 46 := by
  sorry

/--
No infinite $B_3$ set $A \subseteq \mathbb{N}$ can have positive regular asymptotic growth
$\lvert A \cap \{1, \ldots, N\}\rvert / N^{1/3} \to c > 0$.

See Theorem 1(b) of the companion paper
[doi:10.5281/zenodo.25465347](https://doi.org/10.5281/zenodo.25465347).
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000017"]
theorem erdos_41.variants.no_positive_regular_limit (A : Set ℕ)
    (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) {c : ℝ}
    (hlim : Tendsto (fun N ↦ ((A ∩ Icc 1 N).ncard : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ))
      atTop (nhds c)) :
    c = 0 := by
  sorry

end Erdos41
