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
# Mathoverflow 210811

Small degree vertices in minimally tough graphs, and Kriesell's conjecture.

*References:*
- [mathoverflow/210811](https://mathoverflow.net/questions/210811)
  asked by user [*Daniel Soltész*](https://mathoverflow.net/users/38267/daniel-solt%c3%a9sz)
- [KSV18] Katona, Gyula Y. and Soltész, Dániel and Varga, Kitti, *Properties of minimally
  $t$-tough graphs*. Discrete Math. 341 (2018), 221-231.
  [arXiv:1604.02746](https://arxiv.org/abs/1604.02746)
- [KaVa18] Katona, Gyula Y. and Varga, Kitti, *Minimal toughness in special graph classes*.
  [arXiv:1802.00055](https://arxiv.org/abs/1802.00055)
- [ZhSu24] Zheng, Wei and Sun, Lei, *Disproof of a conjecture on minimally $t$-tough graphs*.
  Discrete Math. 347 (2024), 113982.
- [Ha25] Hasanvand, Morteza, *On the existence of minimally tough graphs having large minimum
  degrees*. [arXiv:2505.08131](https://arxiv.org/abs/2505.08131)
-/

@[expose] public section

open SimpleGraph

namespace Mathoverflow210811

variable {V : Type*}

/-- The number of connected components of the graph $G - S$ obtained from $G$ by deleting the
vertices in $S$. -/
noncomputable def numComponents (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

/-- A graph $G$ is $t$-tough if deleting any set $S$ of vertices that disconnects the graph
leaves at most $|S| / t$ components, that is, $t \cdot c(G - S) \leq |S|$ whenever
$c(G - S) > 1$ [KaVa18]. A disconnected graph is not $t$-tough for any $t > 0$ (take
$S = \emptyset$), and a complete graph is $t$-tough for every $t$. -/
def IsTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Set V, 1 < numComponents G S → t * numComponents G S ≤ S.ncard

/-- The toughness of $G$ is $t$: the graph is $t$-tough, but not $t'$-tough for any $t' > t$.
The toughness of a complete graph is infinite, so `HasToughness ⊤ t` holds for no `t`. -/
def HasToughness (G : SimpleGraph V) (t : ℝ) : Prop :=
  IsTough G t ∧ ∀ t' > t, ¬ IsTough G t'

/-- A graph $G$ is minimally $t$-tough if the toughness of $G$ is $t$ and the deletion of any
edge from $G$ decreases the toughness [KSV18]. For a finite graph the toughness of $G - e$ is
attained by some set of vertices, so it is less than $t$ exactly when $G - e$ is not
$t$-tough.

The question on Mathoverflow only asks that $G$ is $t$-tough and that no $G - e$ is $t$-tough.
Under that reading the one-vertex graph is minimally $t$-tough for every $t$ and has no vertex
of degree $1$. We use the definition from the paper [KSV18] of the author of the question,
which excludes complete graphs. -/
def IsMinimallyTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  HasToughness G t ∧ ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t

/-- Every graph is $0$-tough. -/
@[category test, AMS 5]
theorem isTough_zero (G : SimpleGraph V) : IsTough G 0 := by
  intro S _
  simp

/-- A $t$-tough graph is $t'$-tough for every $t' \leq t$. -/
@[category test, AMS 5]
theorem IsTough.anti {G : SimpleGraph V} {t t' : ℝ} (h : IsTough G t) (ht : t' ≤ t) :
    IsTough G t' := fun S hS =>
  (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans (h S hS)

/-- A complete graph is $t$-tough for every $t$: deleting vertices never disconnects it. -/
@[category test, AMS 5]
theorem isTough_top (t : ℝ) : IsTough (⊤ : SimpleGraph V) t := by
  intro S hS
  exfalso
  have hsub : Subsingleton ((⊤ : SimpleGraph V).induce Sᶜ).ConnectedComponent := by
    refine ⟨fun c d => ?_⟩
    induction c using ConnectedComponent.ind with | _ v =>
    induction d using ConnectedComponent.ind with | _ w =>
    by_cases hvw : v = w
    · rw [hvw]
    · exact ConnectedComponent.sound
        (Adj.reachable (by simpa [Subtype.ext_iff] using hvw))
  have : numComponents (⊤ : SimpleGraph V) S ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
  omega

/-- A complete graph has no finite toughness, so it is not minimally $t$-tough. -/
@[category test, AMS 5]
theorem not_isMinimallyTough_top (t : ℝ) : ¬ IsMinimallyTough (⊤ : SimpleGraph V) t :=
  fun h => h.1.2 (t + 1) (lt_add_one t) (isTough_top (t + 1))

/--
Is it true that there exists $\varepsilon > 0$ such that any minimally $\varepsilon$-tough
graph has a vertex of degree $1$?

The toughness of a finite non-complete graph is rational, so we ask for a rational
$\varepsilon$: for irrational $\varepsilon$ there are no minimally $\varepsilon$-tough graphs.
For every positive rational $t$ there are minimally $t$-tough graphs [KSV18].

Every non-complete $t$-tough graph has minimum degree at least $\lceil 2t \rceil$, and Katona
and Varga [KaVa18] conjectured that every minimally $t$-tough graph has a vertex of degree
$\lceil 2t \rceil$, which is $1$ for $0 < t \leq 1/2$. This generalised Kriesell conjecture
is false for some $t$ slightly larger than $1$ [ZhSu24], see
`Mathoverflow210811.generalized_kriesell_conjecture_false`.
-/
@[category research open, question, AMS 5]
theorem mathoverflow_210811 :
    ∃ ε : ℚ, 0 < ε ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsMinimallyTough G ε → ∃ v, G.degree v = 1 := by
  sorry

/--
**Kriesell's conjecture**: every minimally $1$-tough graph has a vertex of degree $2$.
-/
@[category research open, AMS 5]
theorem kriesell_conjecture (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsMinimallyTough G 1) : ∃ v, G.degree v = 2 := by
  sorry

/--
Katona, Soltész and Varga [KSV18, Theorem 1.7] proved that every minimally $1$-tough graph on
$n$ vertices has a vertex of degree at most $\frac{n}{3} + 1$.
-/
@[category research solved, AMS 5]
theorem kriesell_conjecture.variants.katona_soltesz_varga (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsMinimallyTough G 1) :
    ∃ v, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) / 3 + 1 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Every minimally $1$-tough finite simple graph on $n$ vertices has a vertex of degree strictly
less than $\frac{33}{100} n + 6$, lowering the universal asymptotic minimum-degree slope of
Katona, Soltész and Varga (`kriesell_conjecture.variants.katona_soltesz_varga`) from
$\frac{1}{3}$ to $\frac{33}{100}$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000009&version=1"]
theorem kriesell_conjecture.variants.minDegree_lt_33_over_100 (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsMinimallyTough G 1) :
    ∃ v, (G.degree v : ℝ) < (33 / 100 : ℝ) * (Fintype.card V : ℝ) + 6 := by
  sorry

/--
Kriesell's conjecture holds for regular graphs of degree at most $4$: every regular minimally
$1$-tough finite simple graph of degree $r \leq 4$ has a vertex of degree $2$ (in particular,
no $3$-regular or $4$-regular graph is minimally $1$-tough).
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000009&version=1"]
theorem kriesell_conjecture.variants.regular_degree_le_four (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hr : r ≤ 4) (hReg : G.IsRegularOfDegree r)
    (hG : IsMinimallyTough G 1) : ∃ v, G.degree v = 2 := by
  sorry

/--
The generalised Kriesell conjecture of Katona and Varga [KaVa18] says that every minimally
$t$-tough graph has a vertex of degree $\lceil 2t \rceil$, for every $t > 0$. Zheng and Sun
[ZhSu24] disproved it: for every integer $k \geq 2$ there is a $4$-regular minimally
$\left(1 + \frac{1}{2k - 1}\right)$-tough graph, while $\lceil 2t \rceil = 3$ for
$1 < t \leq 3/2$. See also [Ha25].
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at "https://github.com/synsis/CanonLeanBridge/blob/b2cc4faefc49d9ab272a8b6ec738891fc49d94bc/proofs/Mathoverflow210811_GeneralizedKriesell/Bridge_Mathoverflow210811_GeneralizedKriesell.lean"]
theorem generalized_kriesell_conjecture_false :
    ¬ ∀ t : ℝ, 0 < t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsMinimallyTough G t → ∃ v, G.degree v = ⌈2 * t⌉₊ := by
  sorry

end Mathoverflow210811
