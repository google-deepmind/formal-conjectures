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
# Mathoverflow 443369

Let $G$ be an infinite topologically finitely generated pro-$p$ group that is linear over some
complete Noetherian local ring $R$ (meaning that $G$ embeds continuously into $\mathrm{GL}_n(R)$
for some $n$, where $R$ carries its maximal-ideal adic topology), and let $H = G / K$ be a
just-infinite continuous quotient of $G$. Is $H$ necessarily also linear over $R$?

The question was posed on March 23, 2023 (as a sequel to
[mathoverflow/440941](https://mathoverflow.net/questions/440941) of February 15, 2023, where a
non-just-infinite Heisenberg quotient over $\mathbb{Z}_p[[t]]$ was noted) and edited on
December 7, 2023, following a comment by user `ursua` citing Jaikin-Zapirain (*J. Algebra* 255,
2002). The answer is **no** for every prime $p$: taking $d = 3$ for $p \ne 3$ and $d = 4$ for
$p = 3$ over the characteristic-$0$ complete Noetherian local domain $R = \mathbb{Z}_p[[X]]$
(with maximal ideal $(p, X)$ and finite residue field $\mathbb{F}_p$), the first congruence
subgroup $G = \mathrm{SL}_d^1(\mathbb{Z}_p[[X]])$ is an infinite topologically finitely
generated $R$-linear pro-$p$ group whose mod-$p$ quotient
$\mathrm{SL}_d^1(\mathbb{F}_p[[X]])$ is just-infinite yet admits neither a continuous nor even
an abstract injective group homomorphism into $\mathrm{GL}_n(R)$ for any $n$ (whereas the
equal-characteristic subcase $R = \mathbb{F}_p[[t]]$ remains open).

*Reference:* [mathoverflow/443369](https://mathoverflow.net/questions/443369) asked by
[*Nobody*](https://mathoverflow.net/users/149460/nobody)
-/

@[expose] public section

namespace Mathoverflow443369

/-- A topological group `G` is a pro-`p` group if it is profinite (compact, Hausdorff, totally
disconnected topological group) and every quotient by an open normal subgroup is a `p`-group. -/
def IsProPGroup (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
    ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → IsPGroup p (G ⧸ N)

/-- A topological group `G` is topologically finitely generated if it has a dense finitely
generated subgroup. -/
def IsTopFinitelyGenerated (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ S : Finset G, Dense (Subgroup.closure (S : Set G) : Set G)

/-- A topological group `H` is just-infinite if it is infinite and every quotient by a nontrivial
closed normal subgroup is finite. -/
def IsJustInfinite (H : Type*) [Group H] [TopologicalSpace H] : Prop :=
  Infinite H ∧ ∀ (N : Subgroup H) [N.Normal], IsClosed (N : Set H) → N ≠ ⊥ → Finite (H ⧸ N)

/-- A topological group `G` is linear over a commutative local ring `R` if there exist `n` and a
continuous injective group homomorphism `G →ₜ* GL_n(R)`, where `R` is equipped with its
maximal-ideal adic topology. -/
def IsLinearOver (G : Type*) [Group G] [TopologicalSpace G]
    (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  let : TopologicalSpace R := (IsLocalRing.maximalIdeal R).adicTopology
  ∃ (n : ℕ) (f : G →ₜ* Matrix.GeneralLinearGroup (Fin n) R), Function.Injective f

set_option linter.style.formal_proof_palomar false in
/--
Not every just-infinite continuous quotient `G ⧸ K` of an infinite topologically finitely generated
pro-`p` group `G` linear over a complete Noetherian local ring `R` is linear over `R`, answering
[mathoverflow/443369](https://mathoverflow.net/questions/443369) in the negative.
-/
@[category research solved, question, AMS 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-443369/blob/e82c306534c944971df35ea1787e212728ae6d4c/Mathoverflow443369.lean#L3321"]
theorem mathoverflow_443369 :
    ¬ (∀ (p : ℕ), p.Prime →
      ∀ (G : Type) [Group G] [TopologicalSpace G],
        IsProPGroup p G →
        Infinite G →
        IsTopFinitelyGenerated G →
        ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
          IsAdicComplete (IsLocalRing.maximalIdeal R) R →
          IsLinearOver G R →
          ∀ (K : Subgroup G) [K.Normal],
            IsClosed (K : Set G) →
            IsJustInfinite (G ⧸ K) →
            IsLinearOver (G ⧸ K) R) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
All-prime mixed-characteristic strengthening of the disproof of
[mathoverflow/443369](https://mathoverflow.net/questions/443369): for every prime `p` (including
`p = 2` and `p = 3`), there exist an infinite topologically finitely generated pro-`p` group `G`, a
commutative complete Noetherian local integral domain `R` of characteristic `0` (`ℤ_p⟦X⟧`), and a
closed normal subgroup `K` of `G` such that `G` is continuously linear over `R` and `G ⧸ K` is
just-infinite, yet `G ⧸ K` admits neither a continuous nor an abstract injective group homomorphism
into `GL_n(R)` for any `n : ℕ`.
-/
@[category research solved, AMS 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-443369/blob/e82c306534c944971df35ea1787e212728ae6d4c/Mathoverflow443369.lean#L3297"]
theorem mathoverflow_443369.variants.counterexample_for_all_primes (p : ℕ) (hp : p.Prime) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R) (_ : IsLocalRing R)
      (_ : IsDomain R) (_ : CharZero R)
      (K : Subgroup G) (_ : K.Normal),
      IsProPGroup p G ∧
      Infinite G ∧
      IsTopFinitelyGenerated G ∧
      IsAdicComplete (IsLocalRing.maximalIdeal R) R ∧
      IsLinearOver G R ∧
      IsClosed (K : Set G) ∧
      IsJustInfinite (G ⧸ K) ∧
      ¬ IsLinearOver (G ⧸ K) R ∧
      (∀ (n : ℕ) (f : (G ⧸ K) →* Matrix.GeneralLinearGroup (Fin n) R),
        ¬ Function.Injective f) := by
  sorry

end Mathoverflow443369
