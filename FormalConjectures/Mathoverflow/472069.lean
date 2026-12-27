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
# Mathoverflow 472069: Normality and small doubling

Suppose that $A$ is a finite, generating subset of a group $G$, and that $H$ is a subgroup such
that $A^2$ is a union of left $H$-cosets; moreover, $H$ is maximal subject to this property. Is it
true that if $|A^2| < 2|A|$, then $H$ is normal? Here $A^2$ is the set of all products $aa'$ with
$a, a' \in A$. The author notes that there is quite likely a simple counterexample.

*References:*
- [mathoverflow/472069](https://mathoverflow.net/questions/472069)
-/

@[expose] public section

namespace Mathoverflow472069

variable {G : Type*} [Group G]

/-- The product set $A^2 = \{aa' : a, a' \in A\}$. -/
def sq (A : Set G) : Set G := {x | ∃ a ∈ A, ∃ a' ∈ A, x = a * a'}

/-- $A^2$ is a union of left $H$-cosets, i.e. $x \in A^2$ and $h \in H$ imply $xh \in A^2$. -/
def IsUnionOfLeftCosets (A : Set G) (H : Subgroup G) : Prop :=
  ∀ x ∈ sq A, ∀ h ∈ H, x * h ∈ sq A

/-- If $A$ is a finite generating subset of a group $G$ with $|A^2| < 2|A|$, and $H$ is maximal
among the subgroups such that $A^2$ is a union of left $H$-cosets, is $H$ normal? -/
@[category research open, question, AMS 11 20]
theorem mathoverflow_472069 :
    ∀ (G : Type) [Group G] (A : Set G), A.Finite → Subgroup.closure A = ⊤ →
      (sq A).ncard < 2 * A.ncard →
      ∀ H : Subgroup G, IsUnionOfLeftCosets A H →
        (∀ K : Subgroup G, H ≤ K → IsUnionOfLeftCosets A K → K = H) →
        H.Normal := by
  sorry

end Mathoverflow472069
