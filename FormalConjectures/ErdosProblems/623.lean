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
# Erdős Problem 623

*References:*
- [erdosproblems.com/623](https://www.erdosproblems.com/623)
- [ErHa58] Erdős, P. and Hajnal, A., *On the structure of set mappings*. Acta Math. Acad. Sci.
  Hungar. (1958), 111-133.
- [Er99] Erdős, Paul, *A selection of problems and results in combinatorics*. Combin. Probab.
  Comput. (1999), 1-6.
- [Ko84] Koepke, P., *The consistency strength of the free-subset property for
  $\omega_\omega$*. J. Symbolic Logic 49 (1984), 1198-1204.
- [Le26] Lee, S., *Erdős Problem 623 and the free-subset property* (2026).
  [GitHub](https://github.com/lsngchl/Erdos623/blob/fabea68c8296ce1f538e88bf5c8d4a302dc39c32/main.pdf)
-/

@[expose] public section

open Filter Real Set
open scoped Cardinal Ordinal
namespace Erdos623
universe u

/--
Let $X$ be a set of cardinality $\aleph_\omega$ and $f$ be a function from the finite subsets of
$X$ to $X$ such that $f(A)\not\in A$ for all $A$. Must there exist an infinite $Y\subseteq X$
that is independent - that is, for all finite $B\subset Y$ we have $f(B)\not\in Y$?

Erdős suggested in [Er99] that this problem is 'perhaps undecidable'. Lee [Le26] showed that, over
ZFC, a positive answer is equivalent to Koepke's free-subset property
$\mathrm{Fr}_\omega(\aleph_\omega, \omega)$. By Koepke [Ko84], a positive answer is then
equiconsistent with a measurable cardinal, and the answer is no in $L$. So the question is
**independent of ZFC** if a measurable cardinal is consistent.
-/
@[category research open, question, AMS 3]
theorem erdos_623 : ∀ (X : Type u) (hX : #X = ℵ_ ω)
    (f : Finset X → X), (∀ A : Finset X, f A ∉ A) →
    (∃ Y : Set X, Set.Infinite Y ∧ (∀ (B : Finset X), ↑B ⊆ Y → f B ∉ Y)) := by
  sorry

/--
Erdős and Hajnal [ErHa58] proved that the answer is no if $|X| < \aleph_\omega$: there is an
$f$ with $f(A) \notin A$ for all finite $A$ and no infinite independent set. We require $X$ to be
infinite, since for finite $X$ no such $f$ exists (take $A = X$).
-/
@[category research solved, AMS 3,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000007"]
theorem erdos_623.variants.lt_aleph_omega (X : Type u) (hX₀ : ℵ₀ ≤ #X) (hX : #X < ℵ_ ω) :
    ∃ f : Finset X → X, (∀ A : Finset X, f A ∉ A) ∧
      ∀ Y : Set X, Y.Infinite → ∃ B : Finset X, ↑B ⊆ Y ∧ f B ∈ Y := by
  sorry

end Erdos623
