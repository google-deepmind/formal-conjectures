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
# OEIS A257479

The **kissing number** $K(d)$ in dimension $d$ is the maximum number of non-overlapping unit
spheres in $\mathbb{R}^d$ that can simultaneously touch a central unit sphere. Equivalently,
$K(d)$ is the maximum cardinality $N$ of a set of unit vectors $x_1, \dots, x_N \in S^{d-1}$
satisfying $\langle x_i, x_j \rangle \le \frac{1}{2}$ for all $i \ne j$.

Exact values are known only for $d \in \{1, 2, 3, 4, 8, 24\}$: $K(1) = 2$, $K(2) = 6$,
$K(3) = 12$, $K(4) = 24$, $K(8) = 240$, and $K(24) = 196560$.

*References:*
- [OEIS A257479](https://oeis.org/A257479)
- [Wikipedia: Kissing number](https://en.wikipedia.org/wiki/Kissing_number)
- [Cohn's Table of Spherical Codes](https://cohn.mit.edu/spherical-codes/)
- [Ma26] C. Ma et al., *Finding Kissing Numbers with Game-theoretic Reinforcement Learning*,
  [arXiv:2511.13391v5](https://arxiv.org/abs/2511.13391v5) (2026).
- [BK26] F. Bianchi, Y. Kwon, A. Pappu, and J. Zou,
  *Harnessing the Collective Intelligence of AI Agents in the Wild for New Discoveries*,
  [arXiv:2606.10402v2](https://arxiv.org/abs/2606.10402v2) (2026).
- [Su26] Mar Allen P. Sugui,
  [Formal Certification of Kissing Codes in Dimensions 11 and 13 and Leech-Lift Components for Dimensions 25–31 in Lean 4](https://github.com/mariyaholic/lean-fc-proofs/blob/9a643f2b87f370281c84333e764d6b6edcaa968b/docs/kissing-codes-certify/kissing-codes-certify.pdf),
  2026.
-/

@[expose] public section

namespace OeisA257479

/-- A kissing configuration of `N` unit vectors in $\mathbb{R}^d$ with minimum angular
separation at least $\pi/3$, i.e. pairwise inner product at most $1/2$. -/
def IsKissingConfig (d N : ℕ) : Prop :=
  ∃ x : Fin N → EuclideanSpace ℝ (Fin d),
    (∀ i, ‖x i‖ = 1) ∧
    (∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ (1 / 2 : ℝ))

/-- The spherical kissing number $K(d)$ in dimension $d$ (OEIS A257479). -/
noncomputable def kissingNumber (d : ℕ) : ℕ :=
  sSup {N : ℕ | IsKissingConfig d N}

/-- In dimension $1$, two antipodal unit vectors form a kissing configuration. -/
@[category test, AMS 5 52]
theorem isKissingConfig_1_2 : IsKissingConfig 1 2 := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i =>
    WithLp.toLp 2 fun _ => if i = 0 then (1 : ℝ) else -1
  refine ⟨x, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [x, EuclideanSpace.norm_eq]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [x, PiLp.inner_apply]; norm_num
    · simp [x, PiLp.inner_apply]; norm_num
    · exact absurd rfl hij

/- ## Certified kissing configuration lower bounds -/

/-- **Dimension 11 kissing configuration ($K(11) \ge 604$):** there exists a kissing configuration
of $604$ unit vectors in $\mathbb{R}^{11}$ (improving on $593$), verified in exact
$\mathbb{Z}[\sqrt{2}]$ arithmetic and embedded into `EuclideanSpace ℝ (Fin 11)`.
See [BK26] and [Su26]. -/
@[category research solved, AMS 5 52,
  formal_proof using lean4 at
    "https://github.com/mariyaholic/lean-fc-proofs/blob/9a643f2b87f370281c84333e764d6b6edcaa968b/lean/fc-bridges/FcBridges/Kissing.lean#L73",
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000096&version=1"]
theorem kissing_11_ge_604 : IsKissingConfig 11 604 := by
  sorry

/-- **Dimension 13 rational kissing configuration ($1146 > 1130$):** there exists a kissing
configuration of $1146$ unit vectors in $\mathbb{R}^{13}$ obtained from the PackingStar
rational spherical code (improving on the $1130$-point rational code; the best general bound
in dimension 13 is $1154$). See [Ma26] and [Su26]. -/
@[category research solved, AMS 5 52,
  formal_proof using lean4 at
    "https://github.com/mariyaholic/lean-fc-proofs/blob/9a643f2b87f370281c84333e764d6b6edcaa968b/lean/fc-bridges/FcBridges/Kissing.lean#L127",
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000096&version=1"]
theorem kissing_13_ge_1146 : IsKissingConfig 13 1146 := by
  sorry

/- ## Open exact kissing number questions -/

def kissingNumber_5.answer : ℕ := sorry

/-- What is the exact kissing number $K(5)$ in dimension $5$? Known bounds are
$40 \le K(5) \le 44$. -/
@[category research open, question value, AMS 5 52]
theorem kissingNumber_5 : kissingNumber 5 = kissingNumber_5.answer := by
  sorry

def kissingNumber_11.answer : ℕ := sorry

/-- What is the exact kissing number $K(11)$ in dimension $11$? Known bounds include
$604 \le K(11) \le 867$. -/
@[category research open, question value, AMS 5 52]
theorem kissingNumber_11 : kissingNumber 11 = kissingNumber_11.answer := by
  sorry

def kissingNumber_13.answer : ℕ := sorry

/-- What is the exact kissing number $K(13)$ in dimension $13$? -/
@[category research open, question value, AMS 5 52]
theorem kissingNumber_13 : kissingNumber 13 = kissingNumber_13.answer := by
  sorry

end OeisA257479
