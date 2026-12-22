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
# VP versus VNP

Valiant's algebraic complexity conjecture ($\mathsf{VP} \neq \mathsf{VNP}$) is the algebraic
analogue of $\mathsf{P} \neq \mathsf{NP}$. Over a field $K$, $\mathsf{VP}_K$ consists of
$p$-families of multivariate polynomials computable by polynomial-size division-free arithmetic
circuits, while $\mathsf{VNP}_K$ consists of $p$-definable families obtained as exponential
Boolean sums of families in $\mathsf{VP}_K$.

Over fields of characteristic different from $2$, Valiant proved that the permanent polynomial
family is $\mathsf{VNP}_K$-complete under $p$-projections, so $\mathsf{VP}_K \neq \mathsf{VNP}_K$
is equivalent to the permanent family not belonging to $\mathsf{VP}_K$. In characteristic $2$, the
permanent coincides with the determinant (which lies in $\mathsf{VP}_K$), while
$\mathsf{VP}_K \neq \mathsf{VNP}_K$ remains conjectured over every field $K$.

*References:*
- [Wikipedia: VP vs. VNP problem](https://en.wikipedia.org/wiki/VP_vs._VNP_problem)
- [Wikipedia: List of unsolved problems in computer science](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_computer_science)
- Leslie G. Valiant, *Completeness classes in algebra*, STOC 1979, pp. 249–261.
- Peter Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*,
  Springer, 2000, Chapter 2.
- Amir Shpilka and Amir Yehudayoff, *Arithmetic circuits: A survey of recent results and open
  questions*, Foundations and Trends in Theoretical Computer Science 5(3–4), 2010, pp. 207–388.
-/

@[expose] public section

namespace ComplexityTheory

/--
**$\mathsf{VP} \neq \mathsf{VNP}$ (Valiant's conjecture)**:

For every field $K$, the algebraic complexity classes $\mathsf{VP}_K$ and $\mathsf{VNP}_K$ are
not equal.
-/
@[category research open, AMS 13 68]
theorem VP_ne_VNP (K : Type*) [Field K] : VP K ≠ VNP K := by
  sorry

/--
**$\mathsf{VP}_{\mathbb{C}} \neq \mathsf{VNP}_{\mathbb{C}}$**:

Valiant's conjecture over the complex numbers.
-/
@[category research open, AMS 13 68]
theorem VP_ne_VNP.variants.complex : VP ℂ ≠ VNP ℂ := by
  sorry

/--
**$\mathsf{VP}_{\mathbb{Q}} \neq \mathsf{VNP}_{\mathbb{Q}}$**:

Valiant's conjecture over the rational numbers.
-/
@[category research open, AMS 13 68]
theorem VP_ne_VNP.variants.rat : VP ℚ ≠ VNP ℚ := by
  sorry

/--
**Permanent circuit lower bound**:

Over any field $K$ with $\operatorname{char}(K) \neq 2$, the permanent polynomial family does not
belong to $\mathsf{VP}_K$.

The hypothesis `(2 : K) ≠ 0` is necessary because in characteristic $2$ the permanent equals the
determinant (`permanentFamily_eq_determinantFamily_of_two_eq_zero`), which lies in
$\mathsf{VP}_K$. By Valiant's completeness theorem, this statement is equivalent to
$\mathsf{VP}_K \neq \mathsf{VNP}_K$ whenever $\operatorname{char}(K) \neq 2$.
-/
@[category research open, AMS 13 68]
theorem VP_ne_VNP.variants.permanent_not_mem_VP (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) :
    permanentFamily K ∉ VP K := by
  sorry

/--
The theorem that $\mathsf{VP}_K$ is a subset of $\mathsf{VNP}_K$ for every field $K$.
-/
@[category textbook, AMS 13 68]
theorem VP_subset_VNP (K : Type*) [Field K] : VP K ⊆ VNP K :=
  vp_subset_vnp K

/--
The determinant polynomial family belongs to $\mathsf{VP}_K$ over every field $K$
(Strassen 1973; Berkowitz 1984; Mahajan–Vinay 1997).
-/
@[category textbook, AMS 13 68]
theorem determinantFamily_mem_VP (K : Type*) [Field K] :
    determinantFamily K ∈ VP K := by
  sorry

/--
The permanent polynomial family belongs to $\mathsf{VNP}_K$ over every field $K$
(Valiant 1979).
-/
@[category textbook, AMS 13 68]
theorem permanentFamily_mem_VNP (K : Type*) [Field K] :
    permanentFamily K ∈ VNP K := by
  sorry

end ComplexityTheory
