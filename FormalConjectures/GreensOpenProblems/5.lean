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
# Ben Green's Open Problem 5

*References:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.5)
- [BaSo85] Babai L, Sós VT. Sidon sets in groups and induced subgraphs of Cayley graphs.
  European Journal of Combinatorics. 1985 Jun 1;6(2):101-14.
- [Ke97] Kedlaya, K. S., *Large product-free subsets of finite groups*, J. Combin. Theory
  Ser. A 77 (1997), no. 2, 339–343.
- [Ke09] Kedlaya, K. S., *Product-free subsets of groups, then and now*, Contemp. Math., 479,
  American Mathematical Society, Providence, RI, 2009, 169–177.
- [Go08] Gowers, W. T., *Quasirandom groups*, Combin. Probab. Comput. 17 (2008), no. 3,
  363–387.
-/

@[expose] public section

open scoped MatrixGroups

local notation "SL₂" p => SL(2, ZMod p)

namespace Green5

def green_5.answer : ℝ := sorry

/--
Which finite groups have the smallest biggest product-free sets?

We formalise this as: determine the supremum of exponents $\alpha$ such that every nontrivial
finite group of order $n$ contains a product-free set of size $\geq c n^{\alpha}$ for some
absolute constant $c > 0$. (The trivial group is excluded since its only product-free subset
is empty.) Kedlaya [Ke97] showed that $\alpha = 11/14$ is admissible, and Green suggests this
exponent may well be sharp; the candidate extremal family is the Ree groups ${}^2G_2(q)$,
$q = 3^{2m+1}$.
-/
@[category research open, question value, AMS 5 20]
theorem green_5 :
    IsLUB {α : ℝ | ∃ c > (0 : ℝ), ∀ (G : Type) [Group G] [Fintype G], Nontrivial G →
      ∃ S : Finset G, IsProductFree (S : Set G) ∧
        c * (Fintype.card G : ℝ) ^ α ≤ (S.card : ℝ)}
      green_5.answer := by
  sorry

/--
Kedlaya [Ke97] observed, refining some work of Babai and Sós [BaSo85], that it follows from the
classification of finite simple groups that every finite group $G$ of order $n$ has a
product-free subset of size $\gg n^{11/14}$.
-/
@[category research solved, AMS 5 20]
theorem green_5.variants.kedlaya :
    ∃ c > (0 : ℝ), ∀ (G : Type) [Group G] [Fintype G], Nontrivial G →
      ∃ S : Finset G, IsProductFree (S : Set G) ∧
        c * (Fintype.card G : ℝ) ^ ((11 : ℝ) / 14) ≤ (S.card : ℝ) := by
  sorry

-- TODO(theebayuser): implement Ree groups variant (candidate sharp example for `green_5`)

def green_5.variants.sl_two.answer (p : ℕ) : Finset SL(2, ZMod p) := sorry

/--
A good model problem would be to determine the largest product-free subsets of
$\mathrm{SL}_2(\mathbb{F}_p)$.
-/
@[category research open, question value, AMS 5 20]
theorem green_5.variants.sl_two (p : ℕ) [Fact p.Prime] :
    let S : Finset (SL₂ p) := (green_5.variants.sl_two.answer p)
    MaximalFor (IsProductFree (M := SL₂ p)) Set.ncard (S : Set (SL₂ p)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
For the largest product-free subsets of $\mathrm{SL}_2(\mathbb{F}_p)$ of order $n$, the
best-known upper bound is $O(n^{8/9})$, due to Gowers [Go08].
-/
@[category research solved, AMS 5 20, formal_proof using lean4 at "https://github.com/synsis/CanonLeanBridge/blob/cc6a15a377f1df98c96102db06e037d75307ed85/proofs/Green5_GowersSL2/Bridge_Green5_GowersSL2.lean"]
theorem green_5.variants.gowers_sl_two :
    ∃ C > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime], ∀ S : Finset (SL₂ p),
      IsProductFree (S : Set (SL₂ p)) →
      (S.card : ℝ) ≤ C * (Fintype.card (SL₂ p) : ℝ) ^ ((8 : ℝ) / 9) := by
  sorry

end Green5
