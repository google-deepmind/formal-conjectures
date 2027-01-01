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
# Erdős Problem 696

*References:*
* [erdosproblems.com/696](https://www.erdosproblems.com/696)
* [Turturean's original formalization](https://github.com/davidturturean/erdos-696/blob/4fa1bf2c6ff6f2e0c7024f814614c7455404fdd3/Erdos696/Main.lean#L35), assuming
  the Siegel-Walfisz theorem, the Brun-Titchmarsh inequality, and Mertens' theorem as custom axioms.
* [Banthia's completed proof and report](https://github.com/anotb/erdos-696-palomar/releases/tag/v0.1.0),
  completing the analytic inputs and transporting the result to the definitions below.
-/

@[expose] public section

namespace Erdos696

/--
A strictly-increasing chain of natural numbers $d_1 < d_2 < \dots$ such that consecutive
elements satisfy $d_{i+1} \equiv 1 \pmod{d_i}$, and every element divides $n$ and satisfies
the auxiliary predicate $P$.
-/
def ValidChain (n : ℕ) (P : ℕ → Prop) (s : List ℕ) : Prop :=
  s.IsChain (fun a b => a < b ∧ b ≡ 1 [MOD a]) ∧ ∀ d ∈ s, d ∣ n ∧ P d

open Classical in
/--
$h(n)$ is the largest $\ell$ such that there is a sequence of primes $p_1<\cdots < p_\ell$
all dividing $n$ with $p_{i+1}\equiv 1\pmod{p_i}$.
-/
noncomputable def h (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => ∃ s : List ℕ, s.length = k ∧ ValidChain n Nat.Prime s) n

open Classical in
/--
$H(n)$ is the largest $u$ such that there is a sequence of integers $d_1<\cdots < d_u$
all dividing $n$ with $d_{i+1}\equiv 1\pmod{d_i}$.
-/
noncomputable def H (n : ℕ) : ℕ :=
  Nat.findGreatest
    (fun k => ∃ s : List ℕ, s.length = k ∧ ValidChain n (fun _ => True) s) n

/-- The prime-chain definition has the expected value at $n = 1$. -/
@[category test, AMS 11]
theorem h_one : h 1 = 0 := by
  classical
  rw [h, Nat.findGreatest_eq_zero_iff]
  intro k hk hk_le
  have hk_eq : k = 1 := by omega
  subst k
  rintro ⟨s, hslen, hvalid⟩
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hslen
  suffices p = 1 by grind [Nat.not_prime_one, ValidChain]
  exact Nat.dvd_one.mp (hvalid.2 p (by simp)).1

/--
Is it true that $H(n)/h(n)\to \infty$ for almost all $n$?

Formalised as: for every threshold $M$, the set of $n$ with $h(n) > 0$ and $H(n)/h(n) > M$
has natural density $1$. This is false: in fact, $H(n)/h(n) = 2 + o(1)$ for almost all $n$.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000053&version=1"]
theorem erdos_696 :
    ¬ ∀ M : ℝ,
      {n : ℕ | (h n : ℝ) > 0 ∧ (H n : ℝ) / (h n : ℝ) > M}.HasDensity 1 := by
  sorry

/-- The $k$-fold natural logarithm of $x$. -/
noncomputable def iteratedLog : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => Real.log (iteratedLog k x)

/-- The least number of logarithms needed to reach $e$ or below, with default $0$. -/
noncomputable def logStar (x : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, iteratedLog k x ≤ Real.exp 1 then Nat.find h else 0

/--
Estimate $h(n)$ and $H(n)$.

For almost all $n$, the prime and divisor chains have lengths asymptotic to
$\frac{1}{2}\log_* n$ and $\log_* n$, respectively. Rahil Banthia completed David Turturean's
formalization and transferred the estimates to the chain definitions above.
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000053&version=1"]
theorem erdos_696.variants.normal_orders :
    ∀ ε : ℝ, 0 < ε →
      {n : ℕ | |(h n : ℝ) - (logStar n : ℝ) / 2| ≤ ε * (logStar n : ℝ) ∧
        |(H n : ℝ) - (logStar n : ℝ)| ≤ ε * (logStar n : ℝ)}.HasDensity 1 := by
  sorry

/-- The ratio $H(n)/h(n)$ tends to $2$ in natural density, by the same formalization. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000053&version=1"]
theorem erdos_696.variants.ratio_limit :
    ∀ ε : ℝ, 0 < ε →
      {n : ℕ | (h n : ℝ) > 0 ∧ |(H n : ℝ) / (h n : ℝ) - 2| < ε}.HasDensity 1 := by
  sorry

end Erdos696
