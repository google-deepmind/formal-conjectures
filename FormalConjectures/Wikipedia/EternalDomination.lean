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
# Eternal domination

Guards occupy a set $D$ of vertices of a finite graph $G$. An attacker repeatedly picks a vertex
$v \notin D$. The defender must move one guard from a neighbour $u \in D$ of $v$ to $v$. The set $D$
is an eternal dominating set if the defender can answer every sequence of attacks. The eternal
domination number $\gamma_\infty(G)$ is the minimum size of an eternal dominating set.

It is known that $\alpha(G) \le \gamma_\infty(G) \le \theta(G)$, where $\alpha(G)$ is the
independence number and $\theta(G)$ is the clique cover number [GHH05]. Moreover,
$\gamma_\infty(G) \le \alpha(G)(\alpha(G) + 1)/2$ [KM07].

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Eternal_dominating_set)
- [GHH05] Goddard, W., Hedetniemi, S. M. and Hedetniemi, S. T., *Eternal security in graphs*.
  J. Combin. Math. Combin. Comput. 52 (2005), 169-180.
- [KM07] Klostermeyer, W. F. and MacGillivray, G., *Eternal security in graphs of fixed
  independence number*. J. Combin. Math. Combin. Comput. 63 (2007), 97-101.
- [KM16] Klostermeyer, W. F. and Mynhardt, C. M., *Protecting a graph with mobile guards*.
  Appl. Anal. Discrete Math. 10 (2016), 1-29.
- [KM09] Klostermeyer, W. F. and MacGillivray, G., *Eternal dominating sets in graphs*.
  J. Combin. Math. Combin. Comput. 68 (2009), 97-111.
- [AK26] Adamczewski, T. and Klostermeyer, W. F., *A Counterexample to an Eternal Domination
  Conjecture*. Preprint (2026). [arXiv:2609.11500](https://arxiv.org/abs/2609.11500)
-/

@[expose] public section

open SimpleGraph

namespace EternalDomination

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A family `F` of guard configurations is eternally secure if, from every configuration in `F`,
every attack on an unguarded vertex `v` can be answered by moving a guard from a neighbour `u` of
`v` to `v`, so that the new configuration is again in `F`. -/
def IsEternalFamily (G : SimpleGraph V) (F : Set (Finset V)) : Prop :=
  ∀ D ∈ F, ∀ v ∉ D, ∃ u ∈ D, G.Adj u v ∧ insert v (D.erase u) ∈ F

/-- The eternal domination number $\gamma_\infty(G)$: the least size of a guard configuration
that lies in an eternally secure family. -/
noncomputable def eternalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ F, IsEternalFamily G F ∧ ∃ D ∈ F, D.card = k}

/-- Sanity check: one guard protects a nonempty complete graph. -/
@[category test, AMS 5]
theorem eternalDominationNumber_top [Nonempty V] :
    eternalDominationNumber (⊤ : SimpleGraph V) = 1 := by
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨Set.range fun v : V ↦ {v}, ?_, {Classical.arbitrary V}, ⟨_, rfl⟩, rfl⟩
    rintro _ ⟨w, rfl⟩ v hv
    refine ⟨w, Finset.mem_singleton_self w, (Finset.notMem_singleton.mp hv).symm, v, ?_⟩
    simp
  · refine le_csInf ⟨_, ⟨{Finset.univ}, by simp [IsEternalFamily], _, rfl, rfl⟩⟩ ?_
    rintro k ⟨F, hF, D, hD, rfl⟩
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
    rintro rfl
    obtain ⟨u, hu, -⟩ := hF ∅ hD (Classical.arbitrary V) (Finset.notMem_empty _)
    exact Finset.notMem_empty u hu

/--
Is $\gamma_\infty(G \mathbin{\square} H) \ge \gamma_\infty(G)\gamma_\infty(H)$ for all finite
graphs $G$ and $H$? This is the analogue of Vizing's conjecture for eternal domination.
See also the survey [KM16].
-/
@[category research open, question, AMS 5]
theorem eternal_domination_boxProd :
    ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      eternalDominationNumber G * eternalDominationNumber H ≤
        eternalDominationNumber (G □ H) := by
  sorry

/--
The Gamma-Theta conjecture is false. It stated that $\gamma(G) = \gamma_\infty(G)$ implies
$\gamma_\infty(G) = \theta(G)$ for every graph $G$, where $\gamma(G)$ is the domination number and
$\theta(G)$ is the clique cover number, that is, the chromatic number of the complement; it stems
from [KM09], see [AK26, Conjecture 3.1].

Adamczewski and Klostermeyer [AK26] gave a counterexample: for the complement $G$ of the
Berlekamp–van Lint–Seidel graph, the strongly regular graph with parameters $(243, 22, 1, 2)$, one
has $\gamma(G) = \gamma_\infty(G) = 3$ and $\theta(G) \ge 6$. The value of $\gamma_\infty(G)$ rests on
a computer check that from every dominating set of size $3$ each attack can be answered by moving
to another one.
-/
@[category research solved, AMS 5]
theorem gamma_theta_conjecture :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.dominationNumber = eternalDominationNumber G →
        (eternalDominationNumber G : ℕ∞) = Gᶜ.chromaticNumber := by
  sorry

end EternalDomination
