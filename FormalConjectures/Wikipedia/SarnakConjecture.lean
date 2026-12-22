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
# Sarnak's Möbius disjointness conjecture

Let $X$ be a compact metric space and $T : X \to X$ a continuous map whose topological entropy is
zero. **Sarnak's conjecture** (2010) asserts that the Möbius function $\mu$ is *disjoint* from
$(X, T)$: for every continuous function $f : X \to \mathbb{C}$ and every $x \in X$,
$$\frac{1}{N} \sum_{n = 1}^{N} \mu(n)\, f(T^n x) \to 0 \qquad (N \to \infty).$$

Informally, a deterministic sequence produced by a dynamical system of zero entropy cannot
correlate with the "random-like" signs of the Möbius function. The conjecture is known for many
special systems, such as rotations of the circle, but is open in general. It is closely related to
Chowla's conjecture on correlations of the Liouville function.

*References:*
- P. Sarnak, *Three lectures on the Möbius function, randomness and dynamics*, publications.ias.edu,
  2010.
- T. Tao, *The Chowla conjecture and the Sarnak conjecture*,
  [terrytao.wordpress.com](https://terrytao.wordpress.com/2012/10/14/the-chowla-conjecture-and-the-sarnak-conjecture/),
  2012.
- [Wikipedia, Nilsequence](https://en.wikipedia.org/wiki/Nilsequence#Equivalent_form_for_averaged_Chowla_and_Sarnak_conjectures)
-/

@[expose] public section

open Filter Dynamics
open scoped Topology

namespace SarnakConjecture

/--
**Sarnak's Möbius disjointness conjecture.** If $T$ is a continuous self-map of a compact metric
space $X$ with topological entropy zero, then for every continuous $f : X \to \mathbb{C}$ and every
$x \in X$, the averages $\frac{1}{N} \sum_{n=1}^{N} \mu(n) f(T^n x)$ tend to $0$.
-/
@[category research open, AMS 11 37]
theorem sarnak_conjecture {X : Type} [MetricSpace X] [CompactSpace X] (T : X → X)
    (hT : Continuous T) (h0 : coverEntropy T Set.univ = 0) (f : X → ℂ) (hf : Continuous f)
    (x : X) :
    Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * f (T^[n] x)) / N)
      atTop (𝓝 0) := by
  sorry

/-! ### Sanity checks -/

@[category test, AMS 11]
theorem moebius_one : ArithmeticFunction.moebius 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem moebius_two : ArithmeticFunction.moebius 2 = -1 := by decide +kernel

@[category test, AMS 11]
theorem moebius_four : ArithmeticFunction.moebius 4 = 0 := by decide +kernel

@[category test, AMS 11]
theorem moebius_six : ArithmeticFunction.moebius 6 = 1 := by decide +kernel

/-- $|\mu(n)| \le 1$ for every $n$. -/
@[category test, AMS 11]
theorem abs_moebius_le_one (n : ℕ) : |ArithmeticFunction.moebius n| ≤ 1 :=
  ArithmeticFunction.abs_moebius_le_one

open SetRel Set in
/-- For the identity map, the dynamical entourage of length $n \ge 1$ is the entourage itself. -/
@[category API, AMS 37]
lemma dynEntourage_id (X : Type) [UniformSpace X] (U : SetRel X X) {n : ℕ} (hn : n ≠ 0) :
    dynEntourage (id : X → X) U n = U := by
  ext ⟨x, y⟩
  simp only [dynEntourage, mem_iInter]
  constructor
  · intro h
    simpa using h 0 (Nat.pos_of_ne_zero hn)
  · intro h k _
    simpa using h

open SetRel Set in
/-- The identity map of a nonempty compact metric space has topological entropy zero, so it is a
system to which Sarnak's conjecture applies. -/
@[category test, AMS 37]
theorem coverEntropy_id_eq_zero (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    coverEntropy (id : X → X) univ = 0 := by
  apply le_antisymm
  · unfold coverEntropy
    refine iSup₂_le fun U hU ↦ ?_
    obtain ⟨V, hV, hVsymm, hVU⟩ := symm_of_uniformity hU
    obtain ⟨s, hsfin, hcover⟩ := isCompact_univ.elim_nhds_subcover (fun x ↦ UniformSpace.ball x V)
      (fun x _ ↦ UniformSpace.ball_mem_nhds x hV)
    have hdyn : ∀ n : ℕ, n ≠ 0 → IsDynCoverOf (id : X → X) univ U n (s : Set X) := by
      intro n hn x _
      have hx : x ∈ ⋃ y ∈ s, UniformSpace.ball y V := hcover (mem_univ x)
      simp only [mem_iUnion] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      refine ⟨y, by simpa using hy, ?_⟩
      show (x, y) ∈ dynEntourage (id : X → X) U n
      rw [dynEntourage_id X U hn]
      apply hVU
      exact hVsymm.symm _ _ hxy
    show coverEntropyEntourage (id : X → X) univ U ≤ 0
    have hb : ∀ᶠ n : ℕ in atTop,
        (coverMincard (id : X → X) (univ : Set X) U n : ENNReal) ≤ (s.card : ENNReal) := by
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact_mod_cast (hdyn n hn).coverMincard_le_card
    have hle := ExpGrowth.expGrowthSup_le_of_eventually_le
      (u := fun n : ℕ ↦ (coverMincard (id : X → X) (univ : Set X) U n : ENNReal))
      (v := fun _ : ℕ ↦ (1 : ENNReal)) (b := (s.card : ENNReal)) (by simp) (by simpa using hb)
    refine hle.trans_eq ?_
    exact ExpGrowth.expGrowthSup_const (by simp) (by simp)
  · exact coverEntropy_nonneg _ univ_nonempty

end SarnakConjecture
