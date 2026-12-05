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
# Erdős Problem 161

*References:*
- [erdosproblems.com/161](https://www.erdosproblems.com/161)
- [CFS11] Conlon, David and Fox, Jacob and Sudakov, Benny, Large almost monochromatic subsets in
  hypergraphs. Israel J. Math. (2011), 423--432.
- [Er64] Erdős, Paul, On extremal problems of graphs and generalized graphs. Israel J. Math. 2
  (1964), 183--190.
- [Er90b] Erdős, Paul, Problems and results on graphs and hypergraphs: similarities and differences
  . Mathematics of Ramsey theory (1990), 12-28.
- [Ni08] Nikiforov, Vladimir, Graphs with many $r$-cliques have large complete $r$-partite
  subgraphs. Bull. Lond. Math. Soc. 40 (2008), 23--25.
  [arXiv:math/0703554](https://arxiv.org/abs/math/0703554)
- [Ren26] Ren, Ronan Youyi, Erdős Problem #161 in Lean 4: Unconditional Threshold Windows and the
  Hypergraph Nikiforov Reduction (2026),
  [imperialsailren-netizen/erdos-161-lean](https://github.com/imperialsailren-netizen/erdos-161-lean),
  doi:10.5281/zenodo.24771800.
-/

@[expose] public section

namespace Erdos161

open Filter Asymptotics

def erdos_161.parts.i.answer : ℕ → Set (ℝ × ℝ) := sorry

/--
Let $\alpha\in[0,1/2)$ and $n,t\geq 1$. Let $F^{(t)}(n,\alpha)$ be the smallest $m$ such that we can
$2$-colour the edges of the complete $t$-uniform hypergraph on $n$ vertices such that if $X\subseteq
[n]$ with $\lvert X\rvert \geq m$ then there are at least $\alpha \binom{\lvert X\rvert}{t}$ many
$t$-subsets of $X$ of each colour. For fixed $n,t$ as we change $\alpha$ from $0$ to $1/2$ does
$F^{(t)}(n,\alpha)$ increase continuously or are there jumps? Only one jump?

Here growth is compared up to constant factors as $n\to\infty$. At $\alpha=0$,
each color must occur, following the source's Ramsey convention.
-/
@[category research open, question value, AMS 5]
theorem erdos_161.parts.i :
    ∀ t : ℕ, 1 ≤ t →
      {p | p.1 ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ p.2 ∈ Set.Ico (0 : ℝ) (1 / 2) ∧
        (fun n ↦ (Hypergraph.balancedColoringThreshold n t p.1 : ℝ)) =Θ[atTop]
          (fun n ↦ (Hypergraph.balancedColoringThreshold n t p.2 : ℝ))} =
        erdos_161.parts.i.answer t := by
  sorry

/--
For fixed $t\geq 3$, do all positive densities below $1/2$ give the same asymptotic order?
-/
@[category research open, question, AMS 5]
theorem erdos_161.parts.ii :
    ∀ t : ℕ, 3 ≤ t → ∀ α β : ℝ,
    0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
    (fun n ↦ (Hypergraph.balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
      (fun n ↦ (Hypergraph.balancedColoringThreshold n t β : ℝ)) := by
  sorry

/-!
## Solved bounds, exact-exponent windows, and conditional reduction
-/

set_option linter.style.formal_proof_palomar false in
/--
Probabilistic upper bound via exponential tilting [Er90b, CFS11]: for all $t \ge 2$ and
$\alpha \in (0, 1/2)$, $F^{(t)}(n, \alpha) \le C_{t,\alpha} (\log n)^{1/(t-1)}$ for all
sufficiently large $n$. Formalized unconditionally in [Ren26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/imperialsailren-netizen/erdos-161-lean/blob/baa26a6b6a6c56de950226059867cb9c62a42567/Erdos161.lean#L12"]
theorem erdos_161.variants.upper_bound :
    ∀ t : ℕ, 2 ≤ t → ∀ α : ℝ, 0 < α → α < 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        (Hypergraph.balancedColoringThreshold n t α : ℝ) ≤
          C * (Real.log (n : ℝ)) ^ (1 / ((t : ℝ) - 1)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Full unconditional resolution for $t = 3$ [CFS11]: for all $\alpha, \beta \in (0, 1/2)$,
$F^{(3)}(n, \alpha) = \Theta_{n\to\infty}(F^{(3)}(n, \beta))$. Formalized unconditionally in [Ren26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/imperialsailren-netizen/erdos-161-lean/blob/baa26a6b6a6c56de950226059867cb9c62a42567/Erdos161.lean#L15"]
theorem erdos_161.variants.three :
    ∀ α β : ℝ, 0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
      (fun n ↦ (Hypergraph.balancedColoringThreshold n 3 α : ℝ)) =Θ[atTop]
        (fun n ↦ (Hypergraph.balancedColoringThreshold n 3 β : ℝ)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Conlon–Fox–Sudakov polylogarithmic lower bound: for all $t \ge 2$ and $\alpha \in (0, 1/2)$,
there exist $\delta, c > 0$ such that $F^{(t)}(n, \alpha) \ge c (\log n)^\delta$ eventually.
Formalized unconditionally in [Ren26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/imperialsailren-netizen/erdos-161-lean/blob/baa26a6b6a6c56de950226059867cb9c62a42567/Erdos161.lean#L18"]
theorem erdos_161.variants.cfs08_lower_bound :
    ∀ t : ℕ, 2 ≤ t → ∀ α : ℝ, 0 < α → α < 1 / 2 →
      ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        c * (Real.log (n : ℝ)) ^ δ ≤ (Hypergraph.balancedColoringThreshold n t α : ℝ) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Quantitative single-jump theorem for $t = 4$ on $(343 / 838, 1 / 2)$, proved unconditionally in
[Ren26] via link-pigeonhole and $4$-point Bernstein duality.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/imperialsailren-netizen/erdos-161-lean/blob/baa26a6b6a6c56de950226059867cb9c62a42567/Erdos161.lean#L21"]
theorem erdos_161.variants.four_window :
    ∀ α β : ℝ, 343 / 838 < α → α < 1 / 2 → 343 / 838 < β → β < 1 / 2 →
      (fun n ↦ (Hypergraph.balancedColoringThreshold n 4 α : ℝ)) =Θ[atTop]
        (fun n ↦ (Hypergraph.balancedColoringThreshold n 4 β : ℝ)) := by
  sorry

/-- Auxiliary binomial-power sum $S_t(z) = \sum_{k=0}^{t-3} \binom{t-3}{k} (z + k)^t$. -/
noncomputable def erdos161PowerSum (t : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (t - 2), ((Nat.choose (t - 3) k : ℝ) * (z + (k : ℝ)) ^ t)

/-- Universal cubic divided-difference discrepancy half-width $\Delta_{\mathrm{CFS}}(t)$
at the fixed rational nodes $z \in \{0, 1/4, 5/4, 4\}$. -/
noncomputable def erdos161UniversalGap (t : ℕ) : ℝ :=
  (55 * (Nat.factorial t : ℝ)) /
    (16 * (33 * erdos161PowerSum t 0
         + 44 * erdos161PowerSum t (1 / 4)
         + 12 * erdos161PowerSum t (5 / 4)
         + erdos161PowerSum t 4))

@[category test, AMS 5]
theorem erdos161PowerSum_four_zero : erdos161PowerSum 4 0 = 1 := by
  norm_num [erdos161PowerSum, Finset.sum_range_succ]

@[category test, AMS 5]
theorem erdos161UniversalGap_four_bounds :
    0 < erdos161UniversalGap 4 ∧ erdos161UniversalGap 4 < 1 / 2 := by
  norm_num [erdos161UniversalGap, erdos161PowerSum, Finset.sum_range_succ]

set_option linter.style.formal_proof_palomar false in
/--
Universal exact-exponent discrepancy window for all $t \ge 4$ near $1 / 2$: for every $t \ge 4$
and $\alpha, \beta \in (1/2 - \Delta_{\mathrm{CFS}}(t), 1/2)$,
$F^{(t)}(n, \alpha) = \Theta_{t,\alpha}((\log n)^{1/(t-1)})$ and
$F^{(t)}(n, \alpha) = \Theta_{t,\alpha,\beta}(F^{(t)}(n, \beta))$. Formalized unconditionally in [Ren26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/imperialsailren-netizen/erdos-161-lean/blob/baa26a6b6a6c56de950226059867cb9c62a42567/Erdos161.lean#L24"]
theorem erdos_161.variants.all_t_window :
    ∀ t : ℕ, 4 ≤ t →
      ∀ α β : ℝ,
        1 / 2 - erdos161UniversalGap t < α → α < 1 / 2 →
        1 / 2 - erdos161UniversalGap t < β → β < 1 / 2 →
        ((fun n ↦ (Hypergraph.balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
          (fun n ↦ (Real.log (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)))) ∧
        ((fun n ↦ (Hypergraph.balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
          (fun n ↦ (Hypergraph.balancedColoringThreshold n t β : ℝ))) := by
  sorry

/--
`HypergraphNikiforovAt t d`: every $N$-vertex $t$-uniform hypergraph containing at least
$\varepsilon N^d$ copies of $K_d^{(t)}$ contains a complete $d$-partite $t$-uniform subhypergraph
$K_d^{(t)}(m)$ with part size $m \ge c (\log N)^{1/(t-1)}$.
-/
def HypergraphNikiforovAt (t d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ H : Finset (Finset (Fin N)),
      H ⊆ (Finset.univ : Finset (Fin N)).powersetCard t →
      ε * (N : ℝ) ^ d ≤
        ((((Finset.univ : Finset (Fin N)).powersetCard d).filter
          (fun S ↦ S.powersetCard t ⊆ H)).card : ℝ) →
      ∃ (m : ℕ) (V : Fin d → Finset (Fin N)),
        c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (m : ℝ) ∧
        (∀ i j : Fin d, i ≠ j → Disjoint (V i) (V j)) ∧
        (∀ i : Fin d, (V i).card = m) ∧
        (∀ e : Finset (Fin N), e.card = t →
          (∀ x ∈ e, ∃ i : Fin d, x ∈ V i) →
          (∀ i : Fin d, ∀ x ∈ e, ∀ y ∈ e, x ∈ V i → y ∈ V i → x = y) →
          e ∈ H)

/-- The Hypergraph Nikiforov Conjecture for all uniformities $t \ge 2$ and clique orders
$d \ge t$. -/
def HypergraphNikiforovConjecture : Prop :=
  ∀ t d : ℕ, 2 ≤ t → t ≤ d → HypergraphNikiforovAt t d

set_option linter.style.formal_proof_palomar false in
/--
Nikiforov's theorem for $2$-graphs [Ni08]: `HypergraphNikiforovAt 2 d` holds unconditionally
for every $d \ge 2$. Formalized in [Ren26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/imperialsailren-netizen/erdos-161-lean/blob/baa26a6b6a6c56de950226059867cb9c62a42567/Erdos161/NikiforovReduction.lean#L860"]
theorem erdos_161.variants.nikiforov_graphs :
    ∀ d : ℕ, 2 ≤ d → HypergraphNikiforovAt 2 d := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Erdős's diagonal multipartite theorem [Er64]: `HypergraphNikiforovAt t t` holds unconditionally
for every $t \ge 2$. Formalized in [Ren26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/imperialsailren-netizen/erdos-161-lean/blob/baa26a6b6a6c56de950226059867cb9c62a42567/Erdos161/NikiforovReduction.lean#L914"]
theorem erdos_161.variants.erdos_1964_diagonal :
    ∀ t : ℕ, 2 ≤ t → HypergraphNikiforovAt t t := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Conditional resolution of Erdős Problem #161: assuming `HypergraphNikiforovConjecture`,
$F^{(t)}(n, \alpha) = \Theta_{n\to\infty}(F^{(t)}(n, \beta))$ holds for all $t \ge 3$ and
all $\alpha, \beta \in (0, 1/2)$. Formalized in [Ren26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/imperialsailren-netizen/erdos-161-lean/blob/baa26a6b6a6c56de950226059867cb9c62a42567/Erdos161/NikiforovReduction.lean#L1543"]
theorem erdos_161.variants.of_hypergraph_nikiforov :
    HypergraphNikiforovConjecture →
      ∀ t : ℕ, 3 ≤ t → ∀ α β : ℝ,
        0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
        (fun n ↦ (Hypergraph.balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
          (fun n ↦ (Hypergraph.balancedColoringThreshold n t β : ℝ)) := by
  sorry

end Erdos161
