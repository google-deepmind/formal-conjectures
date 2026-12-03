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
# Mathoverflow 513767

Does every finitely generated, residually finite group that is not virtually nilpotent admit a
residually finite quotient that is just non-virtually-nilpotent (i.e., not virtually nilpotent,
while every quotient by a nontrivial normal subgroup is virtually nilpotent)?

The answer is no (in every universe `Type u`): B. H. Neumann's $2$-generated subgroup
$G = \langle t, s \rangle \le \prod_{k=0}^{\infty} \mathrm{Alt}(\mathbb{Z}/(2k+5)\mathbb{Z})$
($t_k(x) = x + 1$, $s_k = (0, 1, 2)$) is residually finite and contains
$K = \bigoplus_{k=0}^{\infty} \mathrm{Alt}(\mathbb{Z}/(2k+5)\mathbb{Z})$, and its sole just
non-virtually-nilpotent quotient is $G / K \cong \mathrm{Alt}_{\mathrm{fin}}(\mathbb{Z}) \rtimes
\mathbb{Z}$, which is not residually finite.

*Reference:* [mathoverflow/513767](https://mathoverflow.net/questions/513767) asked by
[*ghc1997*](https://mathoverflow.net/users/542707/ghc1997)
-/

@[expose] public section

namespace Mathoverflow513767

universe u

/-- A group is virtually nilpotent if it contains a finite-index nilpotent subgroup. -/
def VirtuallyNilpotent (G : Type u) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-- A group is just non-virtually-nilpotent if it is not virtually nilpotent while every quotient by
a nontrivial normal subgroup is virtually nilpotent. -/
def JustNonVirtuallyNilpotent (G : Type u) [Group G] : Prop :=
  ¬ VirtuallyNilpotent G ∧
    ∀ (N : Subgroup G) (_ : N.Normal), N ≠ ⊥ → VirtuallyNilpotent (G ⧸ N)

set_option linter.style.formal_proof_palomar false in
/--
Not every finitely generated, residually finite, non-virtually-nilpotent group `G : Type u` admits a
normal subgroup `N` such that `G ⧸ N` is both residually finite and just non-virtually-nilpotent,
answering [mathoverflow/513767](https://mathoverflow.net/questions/513767) in the negative.
-/
@[category research solved, question, AMS 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-513767/blob/de8c32af122b7589bbc3e697dafb70f0485a4243/Mathoverflow513767.lean#L2107"]
theorem mathoverflow_513767 :
    ¬ (∀ (G : Type u) [Group G], Group.FG G → Group.ResiduallyFinite G →
      ¬ VirtuallyNilpotent G → ∃ (N : Subgroup G) (_ : N.Normal),
        Group.ResiduallyFinite (G ⧸ N) ∧ JustNonVirtuallyNilpotent (G ⧸ N)) := by
  sorry

end Mathoverflow513767
