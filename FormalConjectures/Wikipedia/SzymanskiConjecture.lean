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
# Szymanski's conjecture

Szymanski's conjecture says that every permutation $\sigma$ of the vertices of the
$n$-dimensional hypercube $Q_n$ can be routed with edge-disjoint paths in the doubly directed
hypercube. That is, each vertex $v$ gets a path from $v$ to $\sigma(v)$, and no two paths for
different vertices use the same edge in the same direction.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Szymanski%27s_conjecture)
- [Sz89] Szymanski, T. H., *On the permutation capability of a circuit-switched hypercube*.
  Proc. Internat. Conf. on Parallel Processing, Vol. 1 (1989), 103-110.
- [Lu90] Lubiw, A., *Counterexample to a conjecture of Szymanski on hypercube routing*.
  Inform. Process. Lett. 35 (1990), 57-61.
- [GT97] Gu, Q.-P. and Tamaki, H., *Routing a permutation in the hypercube by two sets of edge
  disjoint paths*. J. Parallel Distrib. Comput. 44 (1997), 147-152.
- [BFH01] Baudon, O., Fertin, G. and Havel, I., *Routing permutations and 2-1 routing requests in
  the hypercube*. Discrete Appl. Math. 113 (2001), 43-58.
-/

@[expose] public section

open SimpleGraph

namespace SzymanskiConjecture

/-- The vertices in `A` can be routed for the permutation `σ` of the hypercube `Q_n`: there are
paths `p v` from `v` to `σ v` such that the paths of two different vertices of `A` share no
dart, that is, no edge in the same direction. -/
def RoutesOn (n : ℕ) (σ : Equiv.Perm (Fin n → Bool)) (A : Set (Fin n → Bool)) : Prop :=
  ∃ p : ∀ v, (hypercube n).Walk v (σ v), (∀ v, (p v).IsPath) ∧
    ∀ u ∈ A, ∀ v ∈ A, u ≠ v → (p u).darts.Disjoint (p v).darts

/-- Sanity check: the identity permutation is routed by the trivial paths. -/
@[category test, AMS 5 68]
theorem routesOn_refl (n : ℕ) (A : Set (Fin n → Bool)) : RoutesOn n (Equiv.refl _) A :=
  ⟨fun _ ↦ Walk.nil, fun _ ↦ Walk.IsPath.nil, fun _ _ _ _ _ ↦ by simp⟩

/--
**Szymanski's conjecture** [Sz89]. Every permutation of the vertices of the hypercube $Q_n$ can be
routed with paths that are edge-disjoint in the doubly directed hypercube.
-/
@[category research open, AMS 5 68]
theorem szymanski_conjecture :
    ∀ n (σ : Equiv.Perm (Fin n → Bool)), RoutesOn n σ Set.univ := by
  sorry

/--
Computer search verified Szymanski's conjecture for $n \le 4$ [BFH01].
-/
@[category research solved, AMS 5 68]
theorem szymanski_conjecture.variants.le_four :
    ∀ n ≤ 4, ∀ σ : Equiv.Perm (Fin n → Bool), RoutesOn n σ Set.univ := by
  sorry

/--
The hypercube is $2$-rearrangeable: the vertices can be split into two sets, each of which can be
routed [GT97].
-/
@[category research solved, AMS 5 68]
theorem szymanski_conjecture.variants.two_rearrangeable :
    ∀ n (σ : Equiv.Perm (Fin n → Bool)), ∃ A, RoutesOn n σ A ∧ RoutesOn n σ Aᶜ := by
  sorry

/--
Shortest paths are not enough: for $n \ge 5$ some permutation cannot be routed with
edge-disjoint shortest paths [Lu90].
-/
@[category research solved, AMS 5 68]
theorem szymanski_conjecture.variants.not_shortest :
    ∀ n ≥ 5, ∃ σ : Equiv.Perm (Fin n → Bool), ¬∃ p : ∀ v, (hypercube n).Walk v (σ v),
      (∀ v, (p v).length = (hypercube n).dist v (σ v)) ∧
        Pairwise fun u v ↦ (p u).darts.Disjoint (p v).darts := by
  sorry

end SzymanskiConjecture
