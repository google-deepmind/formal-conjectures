/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 142

*References:*
- [erdosproblems.com/142](https://www.erdosproblems.com/142)
- [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*.
  Ann. Discrete Math. 6 (1980), 89–115. [Page 92](https://www.renyi.hu/~p_erdos/1980-03.pdf#page=4)
-/

@[expose] public section

open Asymptotics Filter
open scoped Topology

namespace Erdos142

noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry

/--
Prove an asymptotic formula for $r_k(N)$, the largest possible size of a subset
of $\{1, \dots, N\}$ that does not contain any non-trivial $k$-term arithmetic progression.
That is, find $f_k$ with $r_k(N) / f_k(N) \to 1$ as $N \to \infty$.
-/
@[category research open, question value, AMS 11]
theorem erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k := by
  sorry

/--
Show that $r_k(N) = o_k(N / \log N)$, where $r_k(N)$ the largest possible size of a subset
of $\{1, \dots, N\}$ that does not contain any non-trivial $k$-term arithmetic progression.
-/
@[category research open, AMS 11]
theorem erdos_142.variants.lower (k : ℕ) (hk : 1 < k) :
    (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  sorry


def erdos_142.variants.isTheta.answer (k : ℕ) : ℕ → ℝ := sorry

/--
Determine the order of magnitude of $r_k(N)$, the largest possible size of a subset
of $\{1, \dots, N\}$ that does not contain any non-trivial $k$-term arithmetic progression.
That is, find $f_k$ with $r_k(N) \asymp_k f_k(N)$.
-/
@[category research open, question value, AMS 11]
theorem erdos_142.variants.isTheta (k : ℕ) :
    (fun N => (r k N : ℝ)) =Θ[atTop] erdos_142.variants.isTheta.answer k := by
  sorry

/--
Is there a $k \geq 3$ for which $r_k(N)/r_{k+1}(N) \to 0$ as $N \to \infty$?
See Szemerédi’s remark in [Er80, p. 92].
-/
@[category research open, question, AMS 11]
theorem erdos_142.variants.ratio :
    ∃ k ≥ 3, Tendsto (fun N => (r k N : ℝ) / r (k + 1) N) atTop (𝓝 0) := by
  sorry

/-- The ratio tends to zero exactly when $r_k(N) = o(r_{k+1}(N))$.
For $N \ge 1$ the singleton $\{1\}$ gives a nonzero denominator. -/
@[category test, AMS 11]
theorem ratio_tendsto_iff_isLittleO (k : ℕ) :
    Tendsto (fun N => (r k N : ℝ) / r (k + 1) N) atTop (𝓝 0) ↔
      (fun N => (r k N : ℝ)) =o[atTop] (fun N => (r (k + 1) N : ℝ)) := by
  symm
  apply isLittleO_iff_tendsto'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h : 1 ≤ r (k + 1) N := by
    unfold r Set.IsAPOfLengthFree.maxCard
    apply le_csSup
    · refine ⟨N, ?_⟩
      rintro _ ⟨S, hS, _, rfl⟩
      exact (Finset.card_le_card hS).trans_eq (Nat.card_Icc _ _)
    · refine ⟨{1}, by simpa using hN, ?_, rfl⟩
      intro s hs hap
      rw [← hap.card]
      exact (Set.encard_mono hs).trans_eq (by simp)
  exact fun h0 => (Nat.cast_ne_zero.mpr (Nat.ne_of_gt h) h0).elim

-- TODO(firsching): at known upper bounds for small k

def erdos_142.variants.three.answer : ℕ → ℝ := sorry

/--
Prove an asymptotic formula for $r_3(N)$, the largest possible size of a subset
of $\{1, \dots, N\}$ that does not contain any non-trivial $3$-term arithmetic progression.
That is, find $f$ with $r_3(N) / f(N) \to 1$ as $N \to \infty$.
-/
@[category research open, question value, AMS 11]
theorem erdos_142.variants.three : (fun N => (r 3 N : ℝ)) ~[atTop] erdos_142.variants.three.answer
    := by
  sorry

end Erdos142
