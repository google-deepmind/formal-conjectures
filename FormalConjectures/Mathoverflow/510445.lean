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
# Mathoverflow 510445: Asymptotics of anti-primorial primes

A prime $p$ is an anti-primorial prime if it cannot be written as the sum of a primorial and a
prime (OEIS A175974). Let $\pi_{ap}(x)$ be the number of such primes at most $x$.
The source asks for an asymptotic expression for $\pi_{ap}(x)$. A Hardy–Littlewood heuristic
in the comments suggests $\pi_{ap}(x)\sim e^{-e^\gamma}\pi(x)$, although the source reports
that this heuristic fits the available numerical data poorly.

*References:*
- [mathoverflow/510445](https://mathoverflow.net/questions/510445).
- [mathoverflow/509908](https://mathoverflow.net/questions/509908).
- [OEIS A175974](https://oeis.org/A175974).
- Asked by [*Maxime Jaccon*](https://mathoverflow.net/users/589392/maxime-jaccon).
-/

@[expose] public section

namespace Mathoverflow510445

open Filter Topology

/-- A prime $p$ is anti-primorial if $p$ is not the sum of a primorial and a prime.
Following OEIS A175974, the empty primorial $1$ is included. -/
def IsAntiPrimorialPrime (p : ℕ) : Prop :=
  p.Prime ∧ ¬ ∃ m q : ℕ, q.Prime ∧ p = primorial m + q

/-- The number $\pi_{ap}(x)$ of anti-primorial primes less than or equal to $x$. -/
noncomputable def count (x : ℝ) : ℕ :=
  {p : ℕ | (p : ℝ) ≤ x ∧ IsAntiPrimorialPrime p}.ncard

/-- Does the proportion of anti-primorial primes among all primes converge to some limit? -/
@[category research open, question, AMS 11]
theorem mathoverflow_510445 :
    ∃ c : ℝ, Tendsto (fun x : ℝ => (count x : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ))
      atTop (𝓝 c) := by
  sorry

/-- Is the heuristic asymptotic $\pi_{ap}(x)\sim e^{-e^\gamma}\pi(x)$ correct? -/
@[category research open, question, AMS 11]
theorem mathoverflow_510445.variants.heuristic :
    Tendsto (fun x : ℝ => (count x : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ))
      atTop (𝓝 (Real.exp (-Real.exp Real.eulerMascheroniConstant))) := by
  sorry

end Mathoverflow510445
