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
# A large odd character degree and the Sylow $2$-subgroup

*Reference:* [mathoverflow/304012](https://mathoverflow.net/questions/304012)
asked by user [*C. Simon*](https://mathoverflow.net/users/99750)

For a finite group $G$, $\operatorname{cd}(G)$ is the set of degrees of the irreducible complex
characters of $G$, i.e. the dimensions of the irreducible finite-dimensional complex
representations of $G$.

Conventions: the hypothesis $n^2 > \frac12 |G|$ is written $|G| < 2n^2$, and
$\max \operatorname{cd}(G) = n$ as `IsGreatest (charDegrees G) n`.

The hypotheses are not vacuous: the alternating group $A_4$ (order $12 = 2^2 \cdot 3$,
$\operatorname{cd}(A_4) = \{1, 3\}$, $9 > 6$) satisfies them, and its Sylow $2$-subgroup $V_4$
is normal and abelian. The asker notes that the answer is yes when $G'' = 1$.
-/

@[expose] public section

namespace Mathoverflow304012

/-- The character degrees $\operatorname{cd}(G)$ of a group $G$: the dimensions of its irreducible
finite-dimensional complex representations. -/
def charDegrees (G : Type) [Group G] : Set ℕ :=
  {d | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ Module.finrank ℂ V = d}

/--
Let $G$ be a finite group with $|G| = 2^\alpha n$, where $n$ is odd and $\alpha \geq 1$. Suppose
that $n = \max \operatorname{cd}(G)$ and $n^2 > \frac12 |G|$. Does $G$ have a normal abelian Sylow
$2$-subgroup?
-/
@[category research open, question, AMS 20]
theorem normal_abelian_sylow_two :
    ∀ (G : Type) [Group G] [Fintype G] (α n : ℕ), 0 < α → Odd n →
      Fintype.card G = 2 ^ α * n → IsGreatest (charDegrees G) n →
      Fintype.card G < 2 * n ^ 2 →
      ∃ P : Sylow 2 G, (P : Subgroup G).Normal ∧ IsMulCommutative (P : Subgroup G) := by
  sorry

end Mathoverflow304012
