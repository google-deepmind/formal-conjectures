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
# Huppert's conjecture

In 2000, Bertram Huppert [Hu00] conjectured that every finite non-abelian simple group $H$ is
essentially determined by its set $\operatorname{cd}(H)$ of complex irreducible character degrees:
if $G$ is any finite group with $\operatorname{cd}(G) = \operatorname{cd}(H)$, then
$G \cong H \times A$ for some finite abelian group $A$.

Huppert verified the conjecture for several families of sporadic and small simple groups in
[Hu00] and subsequent papers; it has since been verified for all sporadic groups, alternating
groups, and many families of finite simple groups of Lie type (including exceptional groups of
Lie type), but remains open in general.

*References:*
- [Hu00] B. Huppert, *Some simple groups which are determined by the set of their character
  degrees I*, Illinois J. Math. 44 (2000), no. 4, 828–842.
  [DOI](https://doi.org/10.1215/ijm/1255984694)
- [To24] H. P. Tong-Viet, *Huppert's Conjecture for finite simple exceptional groups of Lie type*,
  [arXiv:2405.07422](https://arxiv.org/abs/2405.07422) (2024).
-/

@[expose] public section

namespace HuppertConjecture

/--
**Huppert's conjecture** [Hu00].
Let $H$ be a finite non-abelian simple group and let $G$ be a finite group with
$\operatorname{cd}(G) = \operatorname{cd}(H)$. Then $G \cong H \times A$ for some finite
abelian group $A$.
-/
@[category research open, AMS 20]
theorem huppert_conjecture
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    [IsSimpleGroup H] (hH : ¬ IsMulCommutative H)
    (hcd : Group.characterDegrees G = Group.characterDegrees H) :
    ∃ (A : Type) (_ : CommGroup A) (_ : Finite A), Nonempty (G ≃* H × A) := by
  sorry

end HuppertConjecture
