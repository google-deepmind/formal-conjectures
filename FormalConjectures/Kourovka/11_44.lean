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
# Problem 11.44

by L. S. Kazarin

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.44.
- [AK99] B. Amberg, L. S. Kazarin, *On the rank of a product of two finite $p$-groups and nilpotent
  $p$-algebras*, Comm. Algebra 27 (1999), no. 8, 3895--3907.
  [doi:10.1080/00927879908826672](https://doi.org/10.1080/00927879908826672),
  [Zbl 0948.20014](https://zbmath.org/0948.20014)
- [AS21] B. Amberg, Y. Sysak, *Products of locally cyclic groups*, Arch. Math. 117 (2021), 19--28.
  [arXiv:2009.03781](https://arxiv.org/abs/2009.03781)
-/

@[expose] public section

open Group
open scoped Pointwise

namespace Kourovka.«11.44»

/--
For a finite group $X$, we denote by $r(X)$ its sectional rank. Is it true that the sectional rank
of a finite $p$-group, which is a product $AB$ of its subgroups $A$ and $B$, is bounded by some
linear function of $r(A)$ and $r(B)$?

The source does not say whether the linear function may depend on $p$. Here it does not. This
matches the known bound $r(G) \le 4r([\log_2 r] + 2)^2$ for $p > 2$, where
$r = \max(r(A), r(B))$ [AK99]. See `kourovka_11_44.variants.fixed_prime` for the other reading.
-/
@[category research open, question, AMS 20]
theorem kourovka_11_44 :
    ∃ a b c : ℕ, ∀ p : ℕ, p.Prime → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
      ∀ A B : Subgroup G, (A : Set G) * (B : Set G) = Set.univ →
        sectionalRank G ≤ a * sectionalRank A + b * sectionalRank B + c := by
  sorry

/--
For each prime $p$, is the sectional rank of a finite $p$-group $G = AB$ bounded by a linear
function of $r(A)$ and $r(B)$ that may depend on $p$?
-/
@[category research open, question, AMS 20]
theorem kourovka_11_44.variants.fixed_prime :
    ∀ p : ℕ, p.Prime → ∃ a b c : ℕ, ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
      ∀ A B : Subgroup G, (A : Set G) * (B : Set G) = Set.univ →
        sectionalRank G ≤ a * sectionalRank A + b * sectionalRank B + c := by
  sorry

/--
If a finite $p$-group $G = AB$ is a product of two cyclic subgroups $A$ and $B$, then $r(G) \le 2$
for odd $p$ and $r(G) \le 3$ for $p = 2$. The case of odd $p$ is due to Huppert and the case $p = 2$
to Janko; see the introduction of [AS21].
-/
@[category research solved, AMS 20]
theorem kourovka_11_44.variants.cyclic_factors (p : ℕ) (hp : p.Prime) (G : Type) [Group G]
    [Finite G] (hG : IsPGroup p G) (A B : Subgroup G) [IsCyclic A] [IsCyclic B]
    (hAB : (A : Set G) * (B : Set G) = Set.univ) :
    sectionalRank G ≤ if p = 2 then 3 else 2 := by
  sorry

end Kourovka.«11.44»
