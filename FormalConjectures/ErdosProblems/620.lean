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
# Erdős Problem 620

*References:*
- [erdosproblems.com/620](https://www.erdosproblems.com/620)
- [BoHi91] Bollobás, B. and Hind, H. R., *Graphs without large triangle free subgraphs*.
  Discrete Math. (1991), 119-131.
- [ErRo62] Erdős, P. and Rogers, C. A., *The construction of certain graphs*.
  Canadian J. Math. (1962), 702-707.
- [MSV26] Morris, R., Sahasrabudhe, J. and Verstraëte, J., *On the Erdős–Rogers function*.
  arXiv:2607.16118 (2026).
- [MuVe24] Mubayi, D. and Verstraëte, J., *On the order of the classical Erdős–Rogers functions*.
  Bull. London Math. Soc. (2025). arXiv:2401.02548.
- [Sh95] Shearer, J. B., *On the independence number of sparse graphs*.
  Random Structures Algorithms (1995), 269-271.
- [Wo13] Wolfovitz, G., *$K_4$-free graphs without large induced triangle-free subgraphs*.
  Combinatorica (2013), 623-631.
-/

@[expose] public section

open Asymptotics Filter

namespace Erdos620

/-- The maximum number of vertices of an induced triangle-free subgraph of `G` -- that is, the
largest size of a vertex set of `G` spanning no triangle. -/
noncomputable def triangleFreeNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter
    (fun S : Finset V => G.CliqueFreeOn (S : Set V) 3)).sup Finset.card

/-- `f n` is the largest `m` such that every $K_4$-free graph on `n` vertices contains an
induced triangle-free subgraph on `m` vertices. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧ triangleFreeNumber G = k}

/-- Sanity check: `triangleFreeNumber G` is at most the number of vertices of `G`. -/
@[category API, AMS 5]
theorem triangleFreeNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    triangleFreeNumber G ≤ Fintype.card V := by
  classical
  unfold triangleFreeNumber
  apply Finset.sup_le
  intro S _
  simpa using Finset.card_le_card (Finset.subset_univ S)

/-- Any triangle-free vertex set is a lower bound for `triangleFreeNumber`. -/
@[category API, AMS 5]
theorem card_le_triangleFreeNumber {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (hS : G.CliqueFreeOn (S : Set V) 3) : S.card ≤ triangleFreeNumber G := by
  classical
  unfold triangleFreeNumber
  exact Finset.le_sup (f := Finset.card) (by simpa using hS)

/-- Sanity check: `f n ≤ n`, witnessed by the empty graph, which is $K_4$-free. -/
@[category test, AMS 5]
theorem f_le (n : ℕ) : f n ≤ n := by
  calc f n ≤ triangleFreeNumber (⊥ : SimpleGraph (Fin n)) :=
        Nat.sInf_le ⟨⊥, SimpleGraph.cliqueFree_bot (by norm_num), rfl⟩
    _ ≤ n := by simpa using triangleFreeNumber_le_card (⊥ : SimpleGraph (Fin n))

/-- Sanity check: `f 3 = 2`. The triangle $K_3$ is $K_4$-free and its only 3-vertex set is a
triangle, while any two vertices span no triangle. Unlike `f_le`, this depends on both clique
sizes in the definitions: with `CliqueFreeOn _ 2` it would be `1`, and with `CliqueFree 3` it
would be `3`. -/
@[category test, AMS 5]
theorem f_three : f 3 = 2 := by
  classical
  apply le_antisymm
  · calc f 3 ≤ triangleFreeNumber (⊤ : SimpleGraph (Fin 3)) :=
          Nat.sInf_le ⟨⊤, SimpleGraph.cliqueFree_of_card_lt (by simp), rfl⟩
      _ ≤ 2 := by
          unfold triangleFreeNumber
          apply Finset.sup_le
          intro S hS
          by_contra! h
          have hcard : S.card = Fintype.card (Fin 3) := by
            have := Finset.card_le_univ S
            simp only [Fintype.card_fin] at this ⊢
            omega
          obtain rfl := Finset.eq_univ_of_card S hcard
          have hK : (⊤ : SimpleGraph (Fin 3)).IsNClique 3 Finset.univ :=
            ⟨SimpleGraph.IsClique.top _, by simp⟩
          exact (Finset.mem_filter.mp hS).2 (Set.Subset.refl _) hK
  · unfold f
    refine le_csInf ⟨_, ⊥, SimpleGraph.cliqueFree_bot (by norm_num), rfl⟩ ?_
    rintro k ⟨G, -, rfl⟩
    have h := card_le_triangleFreeNumber G ({0, 1} : Finset (Fin 3))
      (SimpleGraph.cliqueFreeOn_of_card_lt G (by decide))
    have h2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    rwa [h2] at h

/-- The order of growth of `f`. -/
noncomputable def erdos_620.answer : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ) * Real.log n)

/--
How large must the largest induced triangle-free subgraph of a $K_4$-free graph on $n$
vertices be? Determine the order of growth of $f(n)$.

Morris, Sahasrabudhe, and Verstraëte [MSV26] proved $f(n) = \Theta(\sqrt{n \log n})$.
-/
@[category research solved, question value, AMS 5,
  formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000002&version=1"]
theorem erdos_620 : (fun n : ℕ => (f n : ℝ)) =Θ[atTop] erdos_620.answer := by
  sorry

/--
The best known lower bound from Shearer [Sh95]:
$f(n) \gg n^{1/2} (\log n)^{1/2} / \log \log n$.
Earlier, Bollobás and Hind [BoHi91] proved $f(n) \gg n^{1/2}$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000190"]
theorem erdos_620.variants.lower_shearer :
    (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n) / Real.log (Real.log n)) ≪
      (fun n : ℕ => (f n : ℝ)) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
The best known upper bound from Mubayi and Verstraëte [MuVe24]:
$f(n) \ll n^{1/2} \log n$.
This improves Wolfovitz's $f(n) \ll n^{1/2} (\log n)^{120}$ [Wo13], which in turn improved
Bollobás and Hind's $f(n) \ll n^{7/10 + o(1)}$ [BoHi91].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/synsis/CanonLeanBridge/blob/affe99b1a63317c82ee51d388142d1a00949022c/proofs/Erdos620_Upper/Bridge_Erdos620_Upper.lean#L61"]
theorem erdos_620.variants.upper_mubayi_verstraete :
    (fun n : ℕ => (f n : ℝ)) ≪ (fun n : ℕ => Real.sqrt n * Real.log n) := by
  sorry

/--
$f(n) = n^{1/2 + o(1)}$, which follows from the two bounds above. Formally, and weaker than
them: for every $\varepsilon > 0$, $n^{1/2 - \varepsilon} \le f(n) \le n^{1/2 + \varepsilon}$
for all sufficiently large $n$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000040"]
theorem erdos_620.variants.exponent_half :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (f n : ℝ) ∧ (f n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  sorry


/-- Any constant multiple of a logarithm is eventually
bounded by any positive power of its argument. -/
@[category API, AMS 5]
theorem eventually_mul_log_le_rpow
    (g : ℕ → ℝ) (hg : Tendsto g atTop atTop)
    (C r : ℝ) (hr : 0 < r) :
    ∀ᶠ n in atTop, C * Real.log (g n) ≤ (g n) ^ r := by

  -- make constant positive
  let D := max C 1
  have hD : 0 < D := by
    dsimp [D]
    exact lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hCD : C ≤ D := le_max_left C 1

  have ho :
      (fun n : ℕ => Real.log (g n)) =o[atTop]
        (fun n : ℕ => (g n) ^ r) :=
    (isLittleO_log_rpow_atTop hr).comp_tendsto hg

  have hb := ho.bound (one_div_pos.mpr hD)

  filter_upwards [hb, tendsto_atTop.1 hg 1] with n hn hn1

  have hg0 : 0 ≤ g n := by linarith
  have hl : 0 ≤ Real.log (g n) :=
    Real.log_nonneg hn1

  change ‖Real.log (g n)‖ ≤
    (1 / D) * ‖(g n) ^ r‖ at hn

  rw [Real.norm_eq_abs, abs_of_nonneg hl,
    Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hg0 r)] at hn

  have hn' : Real.log (g n) ≤ (g n) ^ r / D := by
    simpa [div_eq_mul_inv, mul_comm] using hn

  calc
    C * Real.log (g n) ≤ D * Real.log (g n) :=
      mul_le_mul_of_nonneg_right hCD hl
    _ ≤ (g n) ^ r := by
      simpa [mul_comm] using (le_div_iff₀ hD).mp hn'

/--
Shearer's lower bound and the upper bound of Mubayi and
Verstraëte together imply $f(n) = n^{1/2 + o(1)}$.
-/
@[category test, AMS 5]
theorem erdos_620.tests.bounds_imply_exponent_half :
    (type_of% erdos_620.variants.lower_shearer) →
    (type_of% erdos_620.variants.upper_mubayi_verstraete) →
    (type_of% erdos_620.variants.exponent_half) := by
  intro hLower hUpper ε hε

  -- Extract the constants from the Big-O bounds.
  obtain ⟨CL, hL⟩ := hLower.bound
  obtain ⟨CU, hU⟩ := hUpper.bound

  -- Both n and log n tend to infinity.
  have ht : Tendsto (fun n : ℕ => (n : ℝ))
      atTop atTop :=
    tendsto_natCast_atTop_atTop

  have htLog : Tendsto (fun n : ℕ => Real.log (n : ℝ))
      atTop atTop :=
    Real.tendsto_log_atTop.comp ht

  have htLogLog :
      Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)))
        atTop atTop :=
    Real.tendsto_log_atTop.comp htLog

  -- CU * log n ≤ n ^ ε eventually.
  have hUpperLog :=
    eventually_mul_log_le_rpow
      (fun n : ℕ => (n : ℝ)) ht CU ε hε

  -- CL * log (log n) ≤ (log n) ^ (1/2) eventually.
  have hLowerLog :=
    eventually_mul_log_le_rpow
      (fun n : ℕ => Real.log (n : ℝ))
      htLog CL (1 / 2) (by norm_num)

  -- Combine all eventual inequalities.
  filter_upwards [
    hL, hU, hUpperLog, hLowerLog,
    tendsto_atTop.1 ht 1,
    tendsto_atTop.1 htLog 1,
    tendsto_atTop.1 htLogLog 1
  ] with n hnL hnU hnUL hnLL hn hlog hloglog

  have hnPos : 0 < (n : ℝ) := by linarith
  have hlogPos : 0 < Real.log (n : ℝ) := by linarith
  have hloglogPos :
      0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hf : 0 ≤ (f n : ℝ) := by positivity

  -- Remove norms from the lower bound.
  change
    ‖Real.sqrt ((n : ℝ) * Real.log n) /
      Real.log (Real.log n)‖ ≤ CL * ‖(f n : ℝ)‖
    at hnL

  rw [Real.norm_eq_abs,
    abs_of_nonneg
      (div_nonneg (Real.sqrt_nonneg _) hloglogPos.le),
    Real.norm_eq_abs, abs_of_nonneg hf] at hnL

  -- Remove norms from the upper bound.
  change
    ‖(f n : ℝ)‖ ≤
      CU * ‖Real.sqrt n * Real.log n‖ at hnU

  rw [Real.norm_eq_abs, abs_of_nonneg hf,
    Real.norm_eq_abs,
    abs_of_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) hlogPos.le)]
    at hnU

  constructor

  -- Lower bound: n ^ (1/2 - ε) ≤ f n.
  · change
      CL * Real.log (Real.log n) ≤
        (Real.log n) ^ ((1 : ℝ) / 2) at hnLL

    rw [← Real.sqrt_eq_rpow] at hnLL

    have hsqrt : Real.sqrt (n : ℝ) ≤ (f n : ℝ) := by
      apply le_of_mul_le_mul_right _
        (Real.sqrt_pos.2 hlogPos)
      calc
        Real.sqrt (n : ℝ) * Real.sqrt (Real.log n)
            = Real.sqrt ((n : ℝ) * Real.log n) :=
              (Real.sqrt_mul hnPos.le _).symm
        _ ≤ (CL * (f n : ℝ)) *
              Real.log (Real.log n) :=
              (div_le_iff₀ hloglogPos).mp hnL
        _ = (f n : ℝ) *
              (CL * Real.log (Real.log n)) := by ring
        _ ≤ (f n : ℝ) * Real.sqrt (Real.log n) :=
              mul_le_mul_of_nonneg_left hnLL hf

    calc
      (n : ℝ) ^ ((1 : ℝ) / 2 - ε)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      _ = Real.sqrt n := (Real.sqrt_eq_rpow _).symm
      _ ≤ (f n : ℝ) := hsqrt

  -- Upper bound: f n ≤ n ^ (1/2 + ε).
  · change
      CU * Real.log n ≤ (n : ℝ) ^ ε at hnUL
    calc
      (f n : ℝ) ≤ CU * (Real.sqrt n * Real.log n) := hnU
      _ = Real.sqrt n * (CU * Real.log n) := by ring
      _ ≤ Real.sqrt n * (n : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left hnUL
              (Real.sqrt_nonneg _)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
            rw [Real.sqrt_eq_rpow,
              Real.rpow_add hnPos]

end Erdos620
