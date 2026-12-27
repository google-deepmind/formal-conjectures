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
# Ben Green's Open Problem 90

Green, Eberhard and Mrazović obtained unpublished bounds allowing a small power of $\log p$
and ruling out $p^{1/100}$. Ma, Tang and Xu determined the full range of $K$.

*References:*
- [Gr26] Ben Green, [100 Open Problems, Problem 90](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.90).
- [MTX26] Jie Ma, Quanyu Tang and Max Wenqiang Xu,
  [Almost Affine Invariance Over Prime Fields: Green Problem 90](https://arxiv.org/abs/2605.13454).
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology symmDiff

namespace Green90

/-- The image of $A$ under $x \mapsto ax+b$ in $\mathbb Z/p\mathbb Z$. -/
def affineImage {p : ℕ} (A : Finset (ZMod p)) (a b : ZMod p) : Finset (ZMod p) :=
  A.image fun x ↦ a * x + b

/-- The maximum of $|A \mathbin{\triangle} (aA+b)|$ over integer coefficients
$1 \le |a| \le K$, $|b| \le K$ with $p \nmid a$. The empty maximum is zero. -/
def maxAffineError {p : ℕ} (A : Finset (ZMod p)) (K : ℕ) : ℕ :=
  let box := (Finset.range (2 * K + 1)).image fun (i : ℕ) ↦ (i : ℤ) - K
  (box.filter fun a ↦ ¬ (p : ℤ) ∣ a).sup fun a ↦
    box.sup fun b ↦ (A ∆ affineImage A a b).card

/-- A nonzero multiplier gives an affine permutation of a prime field. -/
@[category API, AMS 11]
theorem card_affineImage {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) : (affineImage A a b).card = A.card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact mul_left_cancel₀ ha (add_right_cancel h)

/-- For an affine permutation, symmetric difference counts twice the points lost from $A$. -/
@[category API, AMS 11]
theorem card_symmDiff_affineImage {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    (A ∆ affineImage A a b).card = 2 * (A \ affineImage A a b).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
    Finset.card_sdiff_comm (card_affineImage A ha b), two_mul]

/-- The reflection $x \mapsto -x-1$ takes $\{0,1\}$ to a disjoint pair modulo $5$. -/
@[category test, AMS 11]
theorem interval_mod_five : maxAffineError ({0, 1} : Finset (ZMod 5)) 1 = 4 := by
  decide

/-- For $\{-1,0,1\}$ modulo $7$, allowing multipliers and shifts up to $2$ doubles the error. -/
@[category test, AMS 11]
theorem centered_interval_mod_seven :
    maxAffineError ({0, 1, 6} : Finset (ZMod 7)) 1 = 2 ∧
      maxAffineError ({0, 1, 6} : Finset (ZMod 7)) 2 = 4 := by
  decide

/-- The filter in which the prime modulus tends to infinity. -/
def primesAtTop : Filter Nat.Primes := comap ((↑) : Nat.Primes → ℕ) atTop

/-- Some family of sets has density tending to $1/2$ and normalized maximum error tending to
zero as $p$ runs through the primes. Both limits concern the same family. -/
def AdmitsAlmostInvariantSets (K : Nat.Primes → ℕ+) : Prop :=
  ∃ A : (p : Nat.Primes) → Finset (ZMod p),
    Tendsto (fun p ↦ ((A p).card : ℝ) / (p : ℝ)) primesAtTop (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto (fun p ↦ (maxAffineError (A p) (K p) : ℝ) / (p : ℝ)) primesAtTop (𝓝 0)

/-- [MTX26, Proposition 3.1]. Every positive integer cutoff $K(p)=o(\log p)$ admits a
family of sets of asymptotic density $1/2$ with uniformly vanishing normalized error. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/MelQiao/lean-proofs/blob/ea0ab1ec82973075f0a8ec7293263f004931c799/Green90/Solution/Green90Construction.lean#L589"]
theorem green_90.variants.construction (K : Nat.Primes → ℕ+)
    (hK : (fun p ↦ (K p : ℝ)) =o[primesAtTop] (fun p ↦ Real.log (p : ℝ))) :
    AdmitsAlmostInvariantSets K := by
  sorry

/-- The uniform obstruction from [MTX26, Proposition 2.1]. For every fixed $c>0$, some
$\varepsilon>0$ works for all sufficiently large primes. If $K \ge c\log p$, every set
within $\varepsilon$ of half density has normalized error greater than $\varepsilon$. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/MelQiao/lean-proofs/blob/ea0ab1ec82973075f0a8ec7293263f004931c799/Green90/Solution/Green90Obstruction.lean#L426"]
theorem green_90.variants.obstruction (c : ℝ) (hc : 0 < c) :
    ∃ ε > (0 : ℝ), ∀ᶠ (p : Nat.Primes) in primesAtTop, ∀ (K : ℕ+) (A : Finset (ZMod p)),
      c * Real.log (p : ℝ) ≤ (K : ℝ) → |(A.card : ℝ) / (p : ℝ) - 1 / 2| ≤ ε →
      ε < (maxAffineError A K : ℝ) / (p : ℝ) := by
  sorry

/-- The admissible cutoffs are exactly those of growth $o(\log p)$ along the primes. -/
def green_90.answer (K : Nat.Primes → ℕ+) : Prop :=
  (fun p ↦ (K p : ℝ)) =o[primesAtTop] (fun p ↦ Real.log (p : ℝ))

/-- Which cutoffs allow a set of density $1/2$ to be almost invariant under every permitted
affine map? [MTX26, Theorem 1.2] answers [Gr26, Problem 90] with $K(p)=o(\log p)$.
Here density $1/2$ means $|A_p|/p \to 1/2$. -/
@[category research solved, question value, AMS 11]
theorem green_90 (K : Nat.Primes → ℕ+) : AdmitsAlmostInvariantSets K ↔ green_90.answer K := by
  refine ⟨?_, green_90.variants.construction K⟩
  rintro ⟨A, hsize, herror⟩
  apply isLittleO_iff.mpr
  intro c hc
  obtain ⟨ε, hε, hbad⟩ := green_90.variants.obstruction c hc
  filter_upwards [hbad, Metric.tendsto_nhds.mp hsize ε hε,
    (tendsto_order.mp herror).2 ε hε] with p hp hsize' herror'
  rw [Real.dist_eq] at hsize'
  have hlt : (K p : ℝ) < c * Real.log (p : ℝ) := by
    by_contra! h
    exact (hp (K p) (A p) h hsize'.le).not_gt herror'
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast p.property.one_le)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (K p : ℝ) by positivity),
    abs_of_nonneg hlog] using hlt.le

end Green90
