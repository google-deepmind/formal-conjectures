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
# Written on the Wall II - Conjecture 395a

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open, with a counterexample
submitted on 28 November 2026 that has not been reviewed.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture395a

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 395a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le |M| + \mu(G[V - A_\delta]) + \mu(G[N(A_2)]),$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$), $M$ is the set of vertices whose degree is
the smallest mode of the degree sequence, $\mu(H)$ is the matching number of $H$, $A_\delta$ is the
set of vertices of minimum degree, $A_2$ is the set of vertices of degree 2, and $N(S)$ is the set
of vertices adjacent to a vertex of $S$.
-/
@[category research open, AMS 5]
theorem conjecture395a (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.degree v = d).card
    let M := Finset.univ.filter fun v => ∀ u, f (G.degree u) ≤ f (G.degree v) ∧
      (f (G.degree u) = f (G.degree v) → G.degree v ≤ G.degree u)
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      M.card + (G.induce (↑Adᶜ : Set α)).matchingNumber +
        (G.induce (↑(N A2) : Set α)).matchingNumber := by
  sorry

/--
WOWII Conjecture 395a holds when every vertex has degree at least $3$, without the connectivity and
order hypotheses. Then $\gamma_2(G) \le \mu(G[V - A_\delta]) + |A_\delta|$ by
`SimpleGraph.kDominationNumber_two_le_induce_add`, and $|A_\delta| \le |M|$ because $A_\delta$ is a
degree class and $M$ is a largest one. The first bound is the case $k = 2$ of Rautenbach and
Volkmann, *New bounds on the $k$-domination number and the $k$-tuple domination number*, Appl.
Math. Lett. 20 (2007) 98–102.
-/
@[category research solved, AMS 5]
theorem conjecture395a.variants.three_le_minDegree (G : SimpleGraph α) [DecidableRel G.Adj]
    (hδ : 3 ≤ G.minDegree) :
    let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.degree v = d).card
    let M := Finset.univ.filter fun v => ∀ u, f (G.degree u) ≤ f (G.degree v) ∧
      (f (G.degree u) = f (G.degree v) → G.degree v ≤ G.degree u)
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      M.card + (G.induce (↑Adᶜ : Set α)).matchingNumber +
        (G.induce (↑(N A2) : Set α)).matchingNumber := by
  intro f M Ad A2 N
  have h := G.kDominationNumber_two_le_induce_add (fun v => hδ.trans (G.minDegree_le_degree v)) Ad
  have h1 := (G.induce (↑(N A2) : Set α)).matchingNumber_nonneg
  have h2 : Ad.card ≤ M.card := by
    rcases isEmpty_or_nonempty α with hα | hα
    · simp [Ad]
    obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v => f (G.degree v))
      Finset.univ_nonempty
    obtain ⟨v₁, hv₁S, hv₁⟩ := Finset.exists_min_image
      (Finset.univ.filter fun v => f (G.degree v) = f (G.degree v₀)) (fun v => G.degree v)
      ⟨v₀, by simp⟩
    rw [Finset.mem_filter] at hv₁S
    have hsub : (Finset.univ.filter fun v => G.degree v = G.degree v₁) ⊆ M := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, fun w => ⟨?_, fun hw => ?_⟩⟩
      · rw [hu.2, hv₁S.2]
        exact hv₀ w (Finset.mem_univ _)
      · rw [hu.2] at hw ⊢
        exact hv₁ w (by simpa [hv₁S.2] using hw)
    obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
    calc Ad.card = f (G.degree w) := by simp [Ad, f, hw]
      _ ≤ f (G.degree v₀) := hv₀ w (Finset.mem_univ _)
      _ = f (G.degree v₁) := hv₁S.2.symm
      _ ≤ M.card := Finset.card_le_card hsub
  have h3 : (Ad.card : ℝ) ≤ M.card := by exact_mod_cast h2
  linarith

end WrittenOnTheWallII.GraphConjecture395a
