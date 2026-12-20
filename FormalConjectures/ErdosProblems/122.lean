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
# Erdős Problem 122

*References:*
- [erdosproblems.com/122](https://www.erdosproblems.com/122)
- [Er97] Erdős, P., *Problems in number theory*. New Zealand J. Math. 26 (1997), 155-160,
  Problem 2, pp. 155-156.
- [Er97e] Erdős, P., *Some of my favourite unsolved problems*. Math. Japon. 46 (1997), 527-537.
- [EPS97] Erdős, P., Pomerance, C. and Sárközy, A., *On locally repeated values of certain
  arithmetic functions, IV*. Ramanujan J. 1 (1997), 227-241.
  [Theorem 1](https://math.dartmouth.edu/~carlp/PDF/paper112.pdf#page=2).
- [Ho26] Hornung, V., *Erdős Problem 122 · Lean proofs of clustering for
  n + τ(n) and n + ω(n)*. Zenodo (2026).
  [DOI 10.5281/zenodo.25455737](https://doi.org/10.5281/zenodo.25455737) ·
  [Proof and verification](https://github.com/muhuuh/erdos-122-lean) ·
  [Original submission](https://github.com/lefttosolve2/open-math-agents/pull/257151).
-/

@[expose] public section

open Filter

namespace Erdos122

/-- Count positive inputs $n$ such that $n+f(n)$ belongs to the open interval $(u,u+h)$.
Distinct inputs count separately even if their outputs coincide. -/
noncomputable def count (f : ℕ → ℕ) (u : ℕ) (h : ℝ) : ℕ :=
  {n : ℕ | 0 < n ∧ (u : ℝ) < ((n + f n : ℕ) : ℝ) ∧ ((n + f n : ℕ) : ℝ) < (u : ℝ) + h}.ncard

/-- The existence variant from [Er97], Problem 2, measuring the scale at the left endpoint.
The interval width relative to $F(u)$ and the number of inputs per unit width can be made
simultaneously arbitrarily large. The catalogue's classification asks about every admissible
width function instead. -/
def Clusters (f : ℕ → ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ A C : ℝ, ∃ᶠ u : ℕ in atTop, ∃ h : ℝ, A * F u ≤ h ∧ C * h ≤ (count f u h : ℝ)

/-- Erdős [Er97] reports clustering of $n+\omega(n)$, where $\omega$ counts distinct prime
factors. For every $A,C>0$, arbitrarily large $u$ admit a width $h\ge A\log\log u$ with
at least $Ch$ inputs. This follows from [EPS97, Theorem 1]. See also [Ho26]. -/
@[category research solved, AMS 11]
theorem erdos_122.variants.omega :
    Clusters (fun n : ℕ => n.primeFactors.card) (fun n : ℕ => Real.log (Real.log n)) := by
  sorry

/-- Erdős [Er97] reports clustering of $n+\tau(n)$, where $\tau$ counts divisors.
Using the scale chosen in [Ho26], for every $A,C>0$, arbitrarily large $u$ admit a width
$h\ge A(\log u)^{\log 2}$ with at least $Ch$ inputs. See [Ho26] for a proof. -/
@[category research solved, AMS 11]
theorem erdos_122.variants.tau :
    Clusters (fun n : ℕ => n.divisors.card) (fun n : ℕ => Real.log n ^ Real.log 2) := by
  sorry

end Erdos122
