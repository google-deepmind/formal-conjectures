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
# Accumulation points of Lonely Runner spectra

For an $n$-tuple of nonzero integer speeds $(v_1, \dots, v_n)$, the *maximum loneliness* is
$$\mathrm{ML}(v_1, \dots, v_n) = \sup_{t \in \mathbb{R}} \min_{1 \le i \le n} \lVert t v_i \rVert,$$
where $\lVert x \rVert$ denotes the distance from $x$ to the nearest integer, and
$\widetilde{\mathcal{S}}(n)$ is the set of all such values. Equivalently, in the view-obstruction
formulation, each $(v_1, \dots, v_n) \in (\mathbb{Z} \setminus \{0\})^n$ defines a $1$-dimensional
proper subtorus $T \subseteq (\mathbb{R}/\mathbb{Z})^n$ whose $L^\infty$-distance to
$(\frac 1 2, \dots, \frac 1 2)$ is $D(T) = \frac 1 2 - \mathrm{ML}(v_1, \dots, v_n)$, giving the
$n$-th *Lonely Runner spectrum* $\mathcal{S}(n) = \frac 1 2 - \widetilde{\mathcal{S}}(n)$.

Kravitz proved the inclusion $\mathcal{S}(n - 1) \subseteq D(\mathcal{S}(n))$ for the derived set
$D(\mathcal{S}(n)) = \mathrm{acc}(\mathcal{S}(n))$ of accumulation points for every $n \ge 2$.
Giri and Kravitz showed that every accumulation point of $\mathcal{S}(n)$ is an upper accumulation
point, proved $D(\mathcal{S}(n)) = \mathcal{S}(n - 1)$ for $n = 2$ and $n = 3$, and conjectured
that $D(\mathcal{S}(n)) = \mathcal{S}(n - 1)$ holds for all $n \ge 2$ (Conjecture 1.5). Yi, Gill,
Kim, and Bu proved the $n = 4$ case $D(\mathcal{S}(4)) = \mathcal{S}(3)$ (Theorem 1.8 of
[arXiv:2610.40694](https://arxiv.org/abs/2610.40694)), leaving $n \ge 5$ open.

*Note:* For the relative maximum-loneliness spectra $\widetilde{\mathcal{S}}_r(B)$ in which a
nonempty finite core $B \subset \mathbb{Z}_{>0}$ is held fixed while $r$ additional positive
integer speeds vary (extending Jain and Kravitz, [arXiv:2411.12684](https://arxiv.org/abs/2411.12684)),
top-order accumulation satisfies $D^{r-1}(\widetilde{\mathcal{S}}_r(B)) = \widetilde{\mathcal{S}}_1(B)$,
whereas core-uniform collapse at depths $r - 2$ and $r - 3$ holds on $(0, \frac 1 4)$ and
$(0, \frac 1 8)$ with sharp cutoffs at $\frac 1 4$ and $\frac 1 8$ (Silver,
[doi:10.5281/zenodo.25771794](https://doi.org/10.5281/zenodo.25771794)). The global unpinned
conjecture $D(\mathcal{S}(n)) = \mathcal{S}(n - 1)$ remains open for all $n \ge 5$.

*References:*
- [arXiv:2304.01462](https://arxiv.org/abs/2304.01462)
  **The structure of Lonely Runner spectra** by *Vikram Giri and Noah Kravitz*,
  Math. Proc. Cambridge Philos. Soc. 180 (2026), 343–361,
  [doi:10.1017/S0305004125101497](https://doi.org/10.1017/S0305004125101497).
- [arXiv:2610.40694](https://arxiv.org/abs/2610.40694)
  **Barely lonely runners: four to seven speeds and short odd relations** by *Hyunjun Yi, Karam Gill,
  Rayoon Kim, and Bryan Bu* (Theorem 1.8 settles $n = 4$).
- N. Kravitz, *Barely lonely runners and very lonely runners: a refined approach to the Lonely
  Runner Problem*, Combin. Theory 1 (2021), #17.
-/

@[expose] public section

namespace Arxiv.«2304.01462»

/--
The maximum loneliness $\mathrm{ML}(v_1, \dots, v_n) = \sup_{t \in \mathbb{R}} \min_i \lVert t v_i \rVert$
of an $n$-tuple of integer speeds.
-/
noncomputable def tupleMaxLoneliness {n : ℕ} (v : Fin n → ℤ) : ℝ :=
  ⨆ t : ℝ, ⨅ i : Fin n, distToNearestInt (t * (v i : ℝ))

/--
The $n$-th maximum loneliness spectrum $\widetilde{\mathcal{S}}(n)$, consisting of all values
$\mathrm{ML}(v_1, \dots, v_n)$ achieved by $n$-tuples of nonzero integer speeds.
-/
def maxLonelinessSpectrum (n : ℕ) : Set ℝ :=
  {x : ℝ | ∃ v : Fin n → ℤ, (∀ i, v i ≠ 0) ∧ tupleMaxLoneliness v = x}

/--
The $n$-th Lonely Runner spectrum $\mathcal{S}(n) = \frac 1 2 - \widetilde{\mathcal{S}}(n)$,
consisting of the $L^\infty$-distances $\frac 1 2 - \mathrm{ML}(v_1, \dots, v_n)$ from
$1$-dimensional proper subtori of $(\mathbb{R}/\mathbb{Z})^n$ to $(\frac 1 2, \dots, \frac 1 2)$.
-/
def lonelyRunnerSpectrum (n : ℕ) : Set ℝ :=
  {d : ℝ | ∃ v : Fin n → ℤ, (∀ i, v i ≠ 0) ∧ 1 / 2 - tupleMaxLoneliness v = d}

/-- For a single runner ($n = 1$), the Lonely Runner spectrum is $\{0\}$. -/
@[category test, AMS 5 11]
theorem lonelyRunnerSpectrum_one : lonelyRunnerSpectrum 1 = {0} := by
  have hML : ∀ {v : Fin 1 → ℤ}, v 0 ≠ 0 → tupleMaxLoneliness v = 1 / 2 := by
    intro v hv
    have hv' : (v 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv
    have hbd : BddAbove (Set.range fun t : ℝ ↦ ⨅ i : Fin 1, distToNearestInt (t * (v i : ℝ))) :=
      ⟨1 / 2, by rintro _ ⟨t, rfl⟩; dsimp; rw [ciInf_unique]; exact abs_sub_round _⟩
    apply le_antisymm
    · refine ciSup_le fun t ↦ ?_
      rw [ciInf_unique]
      exact abs_sub_round _
    · refine le_trans ?_ (le_ciSup hbd (1 / (2 * (v 0 : ℝ))))
      rw [ciInf_unique]
      have hhalf : 1 / (2 * (v 0 : ℝ)) * (v default : ℝ) = 1 / 2 := by
        change 1 / (2 * (v 0 : ℝ)) * (v 0 : ℝ) = 1 / 2
        field_simp
      rw [hhalf]
      norm_num [distToNearestInt, round_eq]
  ext d
  change (∃ v : Fin 1 → ℤ, (∀ i, v i ≠ 0) ∧ 1 / 2 - tupleMaxLoneliness v = d) ↔ d = 0
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hML (hv 0), sub_self]
  · rintro rfl
    exact ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, by rw [hML one_ne_zero, sub_self]⟩

/--
Because $\mathcal{S}(n) = \frac 1 2 - \widetilde{\mathcal{S}}(n)$ is the image of
$\widetilde{\mathcal{S}}(n)$ under the homeomorphic involution $x \mapsto \frac 1 2 - x$, the
derived-set identity $D(\mathcal{S}(n)) = \mathcal{S}(n - 1)$ is equivalent to
$D(\widetilde{\mathcal{S}}(n)) = \widetilde{\mathcal{S}}(n - 1)$.
-/
@[category API, AMS 5 11]
theorem derivedSet_lonelyRunnerSpectrum_iff (n : ℕ) :
    derivedSet (lonelyRunnerSpectrum n) = lonelyRunnerSpectrum (n - 1) ↔
      derivedSet (maxLonelinessSpectrum n) = maxLonelinessSpectrum (n - 1) := by
  let f : ℝ → ℝ := fun x ↦ 1 / 2 - x
  have hinv : Function.Involutive f := fun x ↦ by dsimp [f]; ring
  have hcont : Continuous f := by fun_prop
  have himg : ∀ k, lonelyRunnerSpectrum k = f '' maxLonelinessSpectrum k := by
    intro k; ext d; simp [lonelyRunnerSpectrum, maxLonelinessSpectrum, f]
  have hder : ∀ A : Set ℝ, derivedSet (f '' A) = f '' derivedSet A := fun A ↦ by
    refine Set.Subset.antisymm ?_ (hcont.image_derivedSet hinv.injective)
    intro y hy
    refine ⟨f y, ?_, hinv y⟩
    have h2 : f y ∈ derivedSet (f '' (f '' A)) :=
      hcont.image_derivedSet hinv.injective ⟨y, hy, rfl⟩
    have hff : f '' (f '' A) = A := by
      ext z
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        simpa [hinv a] using ha
      · intro hz
        exact ⟨f z, ⟨z, hz, rfl⟩, hinv z⟩
    rwa [hff] at h2
  rw [himg n, himg (n - 1), hder]
  exact ⟨fun h ↦ hinv.injective.image_injective h, congrArg (Set.image f)⟩

/--
For $2 \le n \le 4$, the set of accumulation points of the $n$-th Lonely Runner spectrum equals
the $(n - 1)$-st Lonely Runner spectrum: $D(\mathcal{S}(n)) = \mathcal{S}(n - 1)$. Proved for
$n = 2, 3$ by Giri and Kravitz (Section 8) and for $n = 4$ by Yi, Gill, Kim, and Bu
([arXiv:2610.40694](https://arxiv.org/abs/2610.40694), Theorem 1.8).
-/
@[category research solved, AMS 5 11]
theorem lonely_runner_spectrum_derivedSet_small (n : ℕ) (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    derivedSet (lonelyRunnerSpectrum n) = lonelyRunnerSpectrum (n - 1) := by
  sorry

/--
**Conjecture 1.5 (Giri–Kravitz, 2026).** For every natural number $n \ge 5$, the set of
accumulation points of the $n$-th Lonely Runner spectrum equals the $(n - 1)$-st Lonely Runner
spectrum:
$$D(\mathcal{S}(n)) = \mathcal{S}(n - 1).$$
-/
@[category research open, AMS 5 11]
theorem lonely_runner_spectrum_derivedSet (n : ℕ) (hn : 5 ≤ n) :
    derivedSet (lonelyRunnerSpectrum n) = lonelyRunnerSpectrum (n - 1) := by
  sorry

end Arxiv.«2304.01462»
