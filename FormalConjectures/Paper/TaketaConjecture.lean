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
# Taketa's Problem (Derived Length and Character Degrees)

For a finite group $G$, let $\operatorname{cd}(G)$ denote the set of degrees of the complex
irreducible characters of $G$, and for a solvable group $G$, let $\operatorname{dl}(G)$ denote its
derived length (the smallest $n \in \mathbb{N}$ such that the $n$-th derived subgroup
$G^{(n)}$ is trivial).

In 1930, Kiyosi Taketa [Ta30] proved that every finite monomial group ($M$-group) is solvable and
satisfies $\operatorname{dl}(G) \le |\operatorname{cd}(G)|$. **Taketa's problem** (also known as
**Taketa's conjecture** or the **Isaacs–Seitz conjecture** [Hu67, Is76]) asks whether this
inequality holds for *every* finite solvable group $G$:
$$\operatorname{dl}(G) \le |\operatorname{cd}(G)|.$$

The inequality is known to hold for all $M$-groups [Ta30], all finite solvable groups with
$|\operatorname{cd}(G)| \le 4$ [Is75], and all finite solvable groups with
$|\operatorname{cd}(G)| = 5$ [Le01]. Gluck [Gl85] established the general linear upper bound
$\operatorname{dl}(G) \le 2 |\operatorname{cd}(G)|$. Keller [Ke02] obtained a logarithmic upper
bound for the derived length of $G / F(G)$ (where $F(G)$ is the Fitting subgroup), yielding the
bound $\operatorname{dl}(G) \le |\operatorname{cd}(G)| + 24\log_2|\operatorname{cd}(G)| + 364$
for the whole group $G$ [Co26, §2]; a purely logarithmic bound remains open, even for finite
$p$-groups, as does Taketa's original bound $\operatorname{dl}(G) \le |\operatorname{cd}(G)|$.

*References:*
- [Ta30] K. Taketa, *Über die Gruppen, deren Darstellungen sich sämtlich auf monomiale Gestalt
  transformieren lassen*, Proc. Imp. Acad. **6** (1930), 31–33.
- [Hu67] B. Huppert, *Endliche Gruppen I*, Springer, 1967, Chapter V, §18.
- [Is75] I. M. Isaacs, *Character degrees and derived length of a solvable group*, Canad. J. Math.
  **27** (1975), 146–151.
- [Is76] I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press, 1976, Chapter 12,
  p. 206.
- [Gl85] D. Gluck, *Bounding the number of character degrees of a solvable group*, J. London Math.
  Soc. (2) **31** (1985), 457–462.
- [Le01] M. L. Lewis, *Derived lengths of solvable groups having five irreducible character degrees
  I*, Algebr. Represent. Theory **4** (2001), 469–489.
- [Ke02] T. M. Keller, *Orbit sizes and character degrees, III*, J. Reine Angew. Math. **545**
  (2002), 1–17, [doi:10.1515/crll.2002.035](https://doi.org/10.1515/crll.2002.035).
- [Co26] J. P. Cossey, M. L. Lewis, A. A. Schaeffer Fry, and H. P. Tong-Viet, *Sylow subgroups and
  the number of irreducible characters of degrees divisible by a prime p*, Bull. London Math. Soc.
  (2026), §2,
  [doi:10.1112/blms.70428](https://doi.org/10.1112/blms.70428).
-/

@[expose] public section

namespace TaketaConjecture

/--
**Taketa's Problem (Conjecture)** [Ta30, Is76]:
For every finite solvable group $G$, the derived length of $G$ is at most the number of distinct
complex irreducible character degrees of $G$:
$$\operatorname{dl}(G) \le |\operatorname{cd}(G)|.$$
-/
@[category research open, AMS 20]
theorem taketa_conjecture (G : Type*) [Group G] [Fintype G] [Group.IsSolvable G] :
    Group.derivedLength G ≤ (Group.characterDegrees G).ncard := by
  sorry

/-- Sanity check: Taketa's conjecture holds for every subsingleton group. -/
@[category test, AMS 20]
theorem taketa_conjecture_subsingleton (G : Type*) [Group G] [Fintype G] [Subsingleton G] :
    Group.derivedLength G ≤ (Group.characterDegrees G).ncard := by
  rw [Group.derivedLength_of_subsingleton]
  exact Nat.zero_le _

end TaketaConjecture
