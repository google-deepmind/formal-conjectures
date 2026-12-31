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
# Erdős Problem 768

*References:*
- [erdosproblems.com/768](https://www.erdosproblems.com/768)
- [Er74b] Erdős, P., *Remarks on some problems in number theory*.
  Math. Balkanica (1974), 197–202.
- [Li26] Li, E., *A Resolution of Erdős Problem 768: the Sylow Divisor Condition*.
  [arXiv:2606.24872v2](https://arxiv.org/abs/2606.24872v2) (2026).
-/

@[expose] public section

namespace Erdos768

open Filter Asymptotics

/-- The defining property of $A$: for every prime $p \mid n$, there is some $d \mid n$ with
$d>1$ and $d \equiv 1 \pmod p$. -/
def HasErdos768Property (n : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ n → ∃ d, d ∣ n ∧ 1 < d ∧ d % p = 1

/-- The divisors $3$, $10$ and $6$ witness the property for the prime factors of $30$. -/
@[category test, AMS 11]
theorem hasErdos768Property_thirty : HasErdos768Property 30 := by
  intro p hp hpd
  have hp_le : p ≤ 30 := Nat.le_of_dvd (by decide) hpd
  refine ⟨if p = 2 then 3 else if p = 3 then 10 else 6, ?_⟩
  interval_cases p <;> norm_num at *

/-- A prime has no divisor other than $1$ that is congruent to $1$ modulo itself. -/
@[category test, AMS 11]
theorem not_hasErdos768Property_prime {p : ℕ} (hp : p.Prime) :
    ¬ HasErdos768Property p := by
  intro h
  obtain ⟨d, hd, hgt, hmod⟩ := h p hp (dvd_refl p)
  rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
  · omega
  · simp at hmod

/-- The counting function $\lvert A \cap [1,N]\rvert$. -/
noncomputable def erdos768Count (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter HasErdos768Property).card

/-- The normalized density $\lvert A \cap [1,N]\rvert/N$. -/
noncomputable def erdos768Density (N : ℕ) : ℝ :=
  (erdos768Count N : ℝ) / (N : ℝ)

/-- The scale $\sqrt{\log N}\log\log N$ appearing in the conjecture. -/
noncomputable def erdos768Scale (N : ℕ) : ℝ :=
  Real.sqrt (Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ))

/-- Let $A \subset \mathbb{N}$ be the set of $n$ such that for every prime $p \mid n$ there is
some $d \mid n$ with $d>1$ and $d \equiv 1 \pmod p$. Is there a constant $c>0$ such that,
for all large $N$,
$$\frac{\lvert A\cap[1,N]\rvert}{N}=
\exp\big(-(c+o(1))\sqrt{\log N}\log\log N\big)?$$ -/
@[category research open, question, AMS 11]
theorem erdos_768 : ∃ c > 0, ∃ error : ℕ → ℝ,
    error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ N in atTop,
      erdos768Density N = Real.exp (-(c + error N) * erdos768Scale N) := by
  sorry

/-- Li [Li26, Theorem 1.1] claims the exact constant $1/(2\sqrt{\log 2})$.
This records the stronger proposed conclusion using the counting function above. -/
@[category research open, question, AMS 11]
theorem erdos_768.variants.explicit_constant :
    Tendsto (fun x : ℝ =>
      Real.log (x / (erdos768Count ⌊x⌋₊ : ℝ)) /
        (Real.sqrt (Real.log x) * Real.log (Real.log x)))
      atTop (nhds (1 / (2 * Real.sqrt (Real.log 2)))) := by
  sorry

end Erdos768
