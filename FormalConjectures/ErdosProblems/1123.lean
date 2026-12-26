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
# Erdős Problem 1123

*References:*
- [erdosproblems.com/1123](https://www.erdosproblems.com/1123)
- [Er81b] Erdős, P., *My Scottish Book 'Problems'*. The Scottish Book (1981), 27-35 (page numbers
  are given for the 2nd edition of The Scottish Book).
- [Fa00] Farah, Ilijas, *Analytic quotients: theory of liftings for quotients over analytic ideals
  on the integers*. Mem. Amer. Math. Soc. (2000), xvi+177.
- [FGVV] Farah, I., Ghasemi, S., Vaccaro, A. and Vignati, A., *Corona rigidity*,
  Theorem 7.8 and Corollary 7.9. [arXiv:2201.11618v3](https://arxiv.org/abs/2201.11618v3).
- [JuKr84] Just, Winfried and Krawczyk, Adam, *On certain Boolean algebras $\mathcal{P}(\omega)/I$*.
  Trans. Amer. Math. Soc. (1984), 411--429.
- [VMR80] van Douwen, Eric K. and Monk, J. Donald and Rubin, Matatyahu, *Some questions about
  Boolean algebras*. Algebra Universalis (1980), 220--243.
- [To89] Todorcevic, Stevo, *Partition problems in topology*. Contemporary Mathematics 84
  (1989).
- [Vi] Vignati, Alessandro, *Rigidity of Roe-like algebras*, Section 2.4.1
  (Definition 2.32 and the following consistency statement).
  [Memoir](https://www.automorph.net/avignati/pdf/HDR.pdf)
-/

@[expose] public section

open Filter

namespace Erdos1123

/-- The filter of sets of natural numbers whose complement has natural density $0$. Sets of
density $0$ are closed under subsets and finite unions, so the sets of this filter are exactly the
sets whose complement has density $0$. -/
def densityFilter : Filter ℕ :=
  generate {s | sᶜ.HasDensity 0}

/-- The filter of sets of natural numbers whose complement has logarithmic density $0$. Sets of
logarithmic density $0$ are closed under subsets and finite unions, so the sets of this filter are
exactly the sets whose complement has logarithmic density $0$. -/
def logDensityFilter : Filter ℕ :=
  generate {s | sᶜ.HasLogDensity 0}

/-- $B_1$, the Boolean algebra of sets of integers modulo sets of density $0$. A set $A$ is
represented by its indicator predicate, and two sets are identified when they differ by a set of
density $0$. The order is inclusion modulo sets of density $0$. -/
abbrev B₁ : Type := Germ densityFilter Prop

/-- $B_2$, the Boolean algebra of sets of integers modulo sets of logarithmic density $0$. -/
abbrev B₂ : Type := Germ logDensityFilter Prop

/-- A complementing set of density $0$ is in `densityFilter`. -/
@[category test, AMS 3 6 11]
theorem mem_densityFilter {s : Set ℕ} (h : sᶜ.HasDensity 0) : s ∈ densityFilter :=
  mem_generate_of_mem h

/-
**Erdős Problem 1123** (prose record). Let $B_1$ be the Boolean algebra of sets of integers modulo
sets of density $0$ (that is, in which two sets are equivalent if and only if they differ by a set
of density $0$) and let $B_2$ be the Boolean algebra of sets modulo sets of logarithmic density
$0$. Prove that $B_1$ and $B_2$ are not isomorphic.

A question of Erdős and Ulam. This problem is **independent of ZFC**, so it is not stated here as
an unconditional theorem: the statement `IsEmpty (B₁ ≃o B₂)` would contradict
`erdos_1123.variants.continuum_hypothesis` in any model of the continuum hypothesis.

* Just and Krawczyk [JuKr84] proved, assuming the continuum hypothesis, that these two algebras
  are isomorphic (see `erdos_1123.variants.continuum_hypothesis`).
* Farah [Fa00, Corollary 3.4.4] proved non-isomorphism under the Open Coloring Axiom
  and Martin's Axiom. The relevant lifting theorem needs only $\mathrm{MA}_{\aleph_1}$
  together with OCA; see [FGVV, Theorem 7.8 and Corollary 7.9]. Here OCA is Todorcevic's axiom [To89],
  rather than the Abraham–Rubin–Shelah axiom with the same name. The consistency of
  Todorcevic's OCA together with $\mathrm{MA}_{\aleph_1}$ relative to ZFC is recorded in
  [Vi, Section 2.4.1].

So the non-isomorphism of $B_1$ and $B_2$ can be neither proved nor disproved from the usual
axioms. The Open Coloring Axiom and Martin's Axiom are not available in Mathlib, so Farah's
conditional result is recorded here in prose only.

The integers are taken to be the natural numbers. Isomorphism of Boolean algebras is isomorphism
of their orders.
-/

/--
Just and Krawczyk [JuKr84] proved, assuming the continuum hypothesis, that $B_1$ and $B_2$ are
isomorphic.
-/
@[category research solved, AMS 3 6 11]
theorem erdos_1123.variants.continuum_hypothesis
    (hCH : Cardinal.continuum = Cardinal.aleph 1) : Nonempty (B₁ ≃o B₂) := by
  sorry

/--
Erdős and Ulam noted that the Boolean algebra modulo finite sets is not isomorphic to $B_1$.
-/
@[category research solved, AMS 3 6]
theorem erdos_1123.variants.cofinite_B₁ : IsEmpty (Germ (cofinite : Filter ℕ) Prop ≃o B₁) := by
  sorry

/--
Erdős and Ulam noted that the Boolean algebra modulo finite sets is not isomorphic to $B_2$.
-/
@[category research solved, AMS 3 6]
theorem erdos_1123.variants.cofinite_B₂ : IsEmpty (Germ (cofinite : Filter ℕ) Prop ≃o B₂) := by
  sorry

end Erdos1123
