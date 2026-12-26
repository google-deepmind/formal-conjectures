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
# Erdős Problem 539

*References:*
- [erdosproblems.com/539](https://www.erdosproblems.com/539)
- [GR99] Granville, A., & Roesler, F. (1999). _The Set of Differences of a Given Set_. The American Mathematical Monthly, 106(4), 338–344.
- [Er73] Erdős, P., _Problems and results on combinatorial number theory_. A survey of combinatorial theory (Proc. Internat. Sympos., Colorado State Univ., Fort Collins, Colo., 1971) (1973), 117-138.
- [Sc+26] Schmitt, J., Gehrunger, T., Dekoninck, J., Bérczi, G., Kreitner, U., Price, L., & Holmes, D. (2026). _ProofCouncil: An LLM Agent for Solving Open Mathematical Problems_. [arXiv:2607.09474](https://arxiv.org/abs/2607.09474), Appendix A, Theorem A.1.
- [SA26] Sarfraz, S., and Ahmed, W. (2026). _Gcd quotients: a quantitative lower bound and sharp fixed-dimensional orders_. [Preprint](https://zenodo.org/records/23481037).
-/

@[expose] public section

open Filter

open scoped Asymptotics Finset

namespace Erdos539

/-- We say that $m$ is a cofactor lower bound for a given $n$ if, for every set $A$ of $n$
non-negative integers, there are at least $m$ cofactors $a / (a, b)$, where $a, b\in A$.-/
def IsCofactorLowerBound (n m : ℕ) : Prop := ∀ A : Finset ℕ, #A = n →
  m ≤ #((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b)

/-- The cofactor threshold $h(n)$, for every positive $n$, is the largest cofactor lower bound
for $n$. -/
noncomputable def cofactorThreshold (n : ℕ) : ℕ :=
  sSup {m | IsCofactorLowerBound n m}

def erdos_539.answer : ℕ → ℝ := sorry

/-- Let $h(n)$ be maximal such that, for any set $A\subseteq \mathbb{N}$ of size $n$, the
set$$\left\{ \frac{a}{(a,b)}: a,b\in A\right\}$$has size at least $h(n)$. Estimate $h(n)$. -/
@[category research open, question value, AMS 5 11]
theorem erdos_539 :
    (fun n ↦ (cofactorThreshold n : ℝ)) =Θ[atTop] erdos_539.answer := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Let $h(n)$ be maximal such that, for any set $A\subseteq \mathbb{N}$ of size $n$, the
set$$\left\{ \frac{a}{(a,b)}: a,b\in A\right\}$$has size at least $h(n)$.
Is $h(n) = \Theta(\sqrt{n})$? -/
@[category research solved, question, AMS 5 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/erdos-539-sqrt-disproof/blob/f4b14f9ef32c111162d3fd587e1c65b27a1524d5/lean/Erdos539SqrtFC.lean#L41-L44"]
theorem erdos_539.variants.sq :
    ¬ ((fun n ↦ (cofactorThreshold n : ℝ)) =Θ[atTop] fun n ↦ √n) := by
  sorry

/-- Erdős and Szemerédi proved that$$n^{1/2} \ll h(n)$$. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000005"]
theorem erdos_539.variants.sq_isBigO :
    (fun n : ℕ ↦ √n) =O[atTop] fun n ↦ (cofactorThreshold n : ℝ) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Is $h(n) = O(\sqrt{n})$? -/
@[category research solved, question, AMS 5 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/erdos-539-sqrt-disproof/blob/f4b14f9ef32c111162d3fd587e1c65b27a1524d5/lean/Erdos539SqrtFC.lean#L36-L39"]
theorem erdos_539.variants.isBigO_sq :
    ¬ ((fun n ↦ (cofactorThreshold n : ℝ)) =O[atTop] fun n ↦ √n) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Let $h(n)$ be maximal such that, for any set $A\subseteq \mathbb{N}$ of size $n$, the
set$$\left\{ \frac{a}{(a,b)}: a,b\in A\right\}$$has size at least $h(n)$.
Is $h(n) = \Theta(n^{2/3})$?
The answer is negative; see [Sc+26, Theorem A.1] and the linked Lean proof. -/
@[category research solved, question, AMS 5 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/erdos-539-formal-conjectures/blob/79897cf9241390eb168572f4a481e29e0e64b5f7/lean/Erdos539/FC.lean#L282-L296"]
theorem erdos_539.variants.sq_cube_root :
    ¬ ((fun n ↦ (cofactorThreshold n : ℝ)) =Θ[atTop]
      fun n ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  sorry

/-- Granville and Roesler [GR99] showed that $$h(n)\ll n^{2/3}$$.-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000005"]
theorem erdos_539.variants.isBigO_sq_cube_root :
    (fun n ↦ (cofactorThreshold n : ℝ)) =O[atTop] fun n ↦ (n : ℝ) ^ ((2 : ℝ) / 3) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- This lower bound is false; see [Sc+26, Theorem A.1] and the linked Lean proof. -/
@[category research solved, question, AMS 5 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/erdos-539-formal-conjectures/blob/79897cf9241390eb168572f4a481e29e0e64b5f7/lean/Erdos539/FC.lean#L282-L296"]
theorem erdos_539.variants.sq_cube_root_isBigO :
    ¬ ((fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) =O[atTop]
      fun n ↦ (cofactorThreshold n : ℝ)) := by
  sorry

noncomputable def erdos_539.variants.limit.answer : Filter ℝ := nhds ((1 : ℝ) / 2)

set_option linter.style.formal_proof_palomar false in
/-- From [Er73]: The determination of
$$
  \lim_{n\to\infty}\frac{\log(h(n))}{\log(n)}
$$
will perhaps be not too difficult.
The limit is $1/2$; see [Sc+26, Theorem A.1] and the linked Lean proof.
-/
@[category research solved, question value, AMS 5 11,
  formal_proof using lean4 at
    "https://github.com/KitaKen1/erdos-539-formal-conjectures/blob/79897cf9241390eb168572f4a481e29e0e64b5f7/lean/Erdos539/FC.lean#L282-L296"]
theorem erdos_539.variants.limit :
    atTop.Tendsto
      (fun n ↦ Real.log (cofactorThreshold n) / Real.log n)
      erdos_539.variants.limit.answer := by
  sorry

/-- Sarfraz and Ahmed [SA26] determine the sharp order on every fixed positive prime support.
For $d\ge1$ and distinct primes $p_1,\ldots,p_d$, let $h_p(n)$ be the minimum gcd-quotient
count over $n$ positive integers with prime factors among these primes. Then
$$h_p(n)=\Theta_d(n^{u_d}),\qquad u_1=1,\qquad
u_d=\min_{a+b=d,\ a,b\ge1}\frac{u_a+u_b}{1+u_a+u_b}\quad(d\ge2).$$
The positive-dimension hypothesis excludes the support containing no primes. -/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at
    "https://github.com/sarimsarfraz/erdos539-results/blob/782930f5f0025558a2e6a6ecb1e5555d3337ed2f/Erdos539/AllDimensionBounds.lean#L56"]
theorem erdos_539.variants.fixed_prime_support :
    ∀ (d : ℕ), 0 < d → ∀ p : Fin d ↪ ℕ, (∀ i, (p i).Prime) →
      (fun n : ℕ ↦ (GcdQuotient.primeSupportedMinimum p n : ℝ)) =Θ[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (GcdQuotient.sharpExponent d : ℝ)) := by
  sorry

end Erdos539
