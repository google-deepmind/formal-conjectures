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
# Erdős Problem 1127

*References:*
- [erdosproblems.com/1127](https://www.erdosproblems.com/1127)
- [ErKa43] Erdős, P. and Kakutani, S., _On non-denumerable graphs_,
  Bull. Amer. Math. Soc. 49 (1943), 457–461.
- [Da72] Davies, R. O., _Partitioning the plane into denumerably many sets
  without repeated distances_, Proc. Cambridge Philos. Soc. 72 (1972), 179–183.
- [Ku87] Kunen, K., _Partitioning Euclidean space_,
  Math. Proc. Cambridge Philos. Soc. 102 (1987), 379–383.
- [Er81b] Erdős, P., _My Scottish Book ‘Problems’_, in *The Scottish Book*,
  pp. 31–32 (second-edition numbering).
-/

@[expose] public section

open Cardinal
open scoped Cardinal

namespace Erdos1127

/--
`Decomposable n` states that $\mathbb{R}^n$ can be decomposed into countably many
sets each of which has pairwise distinct distances (`PairwiseDistinctDistances`, from
`FormalConjecturesForMathlib.Geometry.Metric`).
-/
def Decomposable (n : ℕ) : Prop :=
  ∃ A : ℕ → Set (EuclideanSpace ℝ (Fin n)),
    (⋃ i, A i) = Set.univ ∧ ∀ i, PairwiseDistinctDistances (A i)

/--
**Erdős Problem 1127:**
Can $\mathbb{R}^n$ be decomposed into countably many sets such that all the
pairwise distances within each set are distinct?

The answer is independent of ZFC: it is yes under the continuum hypothesis
(Kunen [Ku87], building on Erdős–Kakutani [ErKa43] for $n = 1$ and
Davies [Da72] for $n = 2$), while Erdős and Hajnal showed that if the continuum
hypothesis fails then even a decomposition of $\mathbb{R}$ into countably many
such sets is impossible.
-/
@[category research solved, AMS 3 52]
theorem erdos_1127 : (𝔠 = ℵ_ 1) ↔ ∀ n : ℕ, Decomposable n := by
  sorry

/--
Kunen [Ku87] proved that, assuming the continuum hypothesis, $\mathbb{R}^n$ can be
decomposed into countably many sets within each of which all pairwise distances
are distinct, for every $n$.
-/
@[category research solved, AMS 3 52]
theorem erdos_1127.variants.kunen (hCH : 𝔠 = ℵ_ 1) : ∀ n, Decomposable n := by
  sorry

/--
Davies [Da72] proved that, assuming the continuum hypothesis, the plane
$\mathbb{R}^2$ can be decomposed into countably many sets without repeated
distances.
-/
@[category research solved, AMS 3 52]
theorem erdos_1127.variants.davies (hCH : 𝔠 = ℵ_ 1) : Decomposable 2 := by
  sorry

/--
Erdős and Kakutani [ErKa43] proved that the continuum hypothesis is equivalent
to the statement that $\mathbb{R} \setminus \{0\}$ is the union of countably many sets, each of
which is linearly independent over $\mathbb{Q}$. In particular, the continuum
hypothesis implies the case $n = 1$ of Erdős Problem 1127.
-/
@[category research solved, AMS 3 52]
theorem erdos_1127.variants.erdos_kakutani :
    (𝔠 = ℵ_ 1) ↔ ∃ A : ℕ → Set ℝ,
      (⋃ i, A i) = ({0} : Set ℝ)ᶜ ∧ ∀ i, LinearIndepOn ℚ id (A i) := by
  sorry

/--
Erdős and Hajnal proved that if the continuum hypothesis fails, then in any
decomposition of $\mathbb{R}$ into countably many sets, one of the sets contains
four points determining only four distances. In particular, $\mathbb{R}$ cannot
be decomposed into countably many sets within each of which all pairwise
distances are distinct.
-/
@[category research solved, AMS 3 52]
theorem erdos_1127.variants.erdos_hajnal (hCH : ℵ_ 1 < 𝔠) :
    ¬ ∃ A : ℕ → Set ℝ,
      (⋃ i, A i) = Set.univ ∧ ∀ i, PairwiseDistinctDistances (A i) := by
  rintro ⟨A, hU, hdist⟩
  have hc : ∀ r : ℝ, ∃ i : ℕ, r ∈ A i := fun r =>
    Set.mem_iUnion.mp (hU.symm ▸ Set.mem_univ r)
  choose c hc using hc
  have hCH₀ : (ℵ_ 1 : Cardinal.{0}) < 𝔠 := by
    have h1 : Cardinal.lift (ℵ_ 1 : Cardinal.{0}) < Cardinal.lift (𝔠 : Cardinal.{0}) := by
      simpa [Cardinal.lift_aleph, Cardinal.lift_continuum] using hCH
    exact Cardinal.lift_lt.mp h1
  let X := (ℵ_ 1 : Cardinal.{0}).out
  have hX_card : #X = ℵ_ 1 := Cardinal.mk_out _
  have hle : #X ≤ #ℝ := by rw [hX_card, Cardinal.mk_real]; exact hCH₀.le
  obtain ⟨⟨ι, hι⟩⟩ : Nonempty (X ↪ ℝ) := hle
  have hpair : ∀ y : ℝ, ∃ x₁ x₂ : X,
      x₁ ≠ x₂ ∧ c (ι x₁ + y) = c (ι x₂ + y) := by
    intro y
    by_contra h
    push Not at h
    have hinj : Function.Injective (fun x : X => c (ι x + y)) := fun a b hab =>
      by_contra fun hne => h a b hne hab
    have h1 : #X ≤ #ℕ := Cardinal.mk_le_of_injective hinj
    rw [hX_card, Cardinal.mk_nat] at h1
    exact not_lt_of_ge h1 (by simp)
  choose x₁ x₂ hne hceq using hpair
  let f : ℝ → X × X × ℕ := fun y => (x₁ y, x₂ y, c (ι (x₁ y) + y))
  have hf_not_inj : ¬ Function.Injective f := fun hinj => by
    have h1 : #ℝ ≤ #(X × X × ℕ) := Cardinal.mk_le_of_injective hinj
    have h2 : #(X × X × ℕ) = ℵ_ 1 := by
      simp only [Cardinal.mk_prod, Cardinal.lift_id, hX_card, Cardinal.mk_nat]
      have h01 : ℵ₀ ≤ ℵ_ 1 := by simp
      rw [Cardinal.mul_eq_left h01 h01 Cardinal.aleph0_ne_zero, Cardinal.mul_eq_self h01]
    rw [Cardinal.mk_real, h2] at h1
    exact not_lt_of_ge h1 hCH₀
  obtain ⟨y₁, y₂, hfeq, hyne⟩ : ∃ y₁ y₂, f y₁ = f y₂ ∧ y₁ ≠ y₂ := by
    by_contra h; push Not at h; exact hf_not_inj fun a b hab => h a b hab
  have hx1 : x₁ y₁ = x₁ y₂ := congrArg Prod.fst hfeq
  have hx2 : x₂ y₁ = x₂ y₂ := congrArg (fun p => p.2.1) hfeq
  have hci : c (ι (x₁ y₁) + y₁) = c (ι (x₁ y₂) + y₂) := congrArg (fun p => p.2.2) hfeq
  set a := ι (x₁ y₁); set b := ι (x₂ y₁); set i := c (a + y₁)
  have hab : a ≠ b := fun h => hne y₁ (hι h)
  have ha1 : a + y₁ ∈ A i := hc (a + y₁)
  have hb1 : b + y₁ ∈ A i := by simpa [a, b, i, hceq y₁] using hc (b + y₁)
  have ha2 : a + y₂ ∈ A i := by simpa [a, i, hx1, hci] using hc (ι (x₁ y₂) + y₂)
  have hb2 : b + y₂ ∈ A i := by
    simpa [b, i, hx2, hx1, hci, hceq y₂] using hc (ι (x₂ y₂) + y₂)
  have hdeq : dist (a + y₁) (b + y₁) = dist (a + y₂) (b + y₂) := by
    simp [Real.dist_eq]
  rcases hdist i _ ha1 _ hb1 _ ha2 _ hb2 (by simpa using hab) (by simpa using hab) hdeq with
    ⟨h1, _⟩ | ⟨h1, h2⟩ <;> exact hyne (by linarith)

/--
The case $n = 0$ is trivially true: $\mathbb{R}^0$ is a single point, so the
distinct-distance condition holds vacuously.
-/
@[category test, AMS 52]
theorem erdos_1127.variants.decomposable_zero : Decomposable 0 := by
  refine ⟨fun _ => Set.univ, Set.iUnion_const _, fun i x _ y _ z _ w _ hxy _ _ => ?_⟩
  exact absurd (Subsingleton.elim x y) hxy

end Erdos1127
