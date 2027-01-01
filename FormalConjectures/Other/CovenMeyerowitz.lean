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
# The Coven–Meyerowitz tiling conjecture for finite sets of integers

This is the T2 necessity problem in the ProofAtlas Top 500 list. The rank varies by edition.
We use the addition bijection from `Arxiv.«2211.15847».Tiles` specialized to integers.
Subtracting the minimum allows negative tile elements without using Laurent polynomials.

*References:*
* [ProofAtlas, Top 500 Open Math Problems](https://www.proofatlas.ai/open-problems/),
  Coven–Meyerowitz Tiling Conjecture for Finite Sets of Integers.
* [CM99] E. M. Coven and A. Meyerowitz, *Tiling the integers with translates of one finite set*,
  J. Algebra 212 (1999), 161–174.
* [Pr26] Jitendra Prajapati, *Coven-Meyerowitz T2 necessity through coprime stripe collapse*,
  [arXiv:2609.22280](https://arxiv.org/abs/2609.22280).
-/

@[expose] public section

namespace CovenMeyerowitz

open Polynomial

/-- For a nonempty finite integer tile, suppose its normalized mask polynomial is divisible
by each $\Phi_{p^{e(p)}}$ for a nonempty finite set of distinct primes $p$ with positive
exponents. Then it is divisible by $\Phi_{\prod_p p^{e(p)}}$.
Jitendra Prajapati proved T2 and formalized the proof in Lean [Pr26]. -/
@[category research solved, AMS 5 11 52]
theorem t2 (F : Finset ℤ) (hF : F.Nonempty) (C : Set ℤ)
    (htile : Function.Bijective (fun p : ↥F × C => (p.1 : ℤ) + (p.2 : ℤ)))
    (S : Finset ℕ) (e : ℕ → ℕ) (hS : S.Nonempty)
    (hp : ∀ q ∈ S, q.Prime) (he : ∀ q ∈ S, 0 < e q)
    (hprimary : ∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣
      ∑ a ∈ F, (X : ℤ[X]) ^ (a - F.min' hF).toNat) :
    cyclotomic (∏ q ∈ S, q ^ e q) ℤ ∣
      ∑ a ∈ F, (X : ℤ[X]) ^ (a - F.min' hF).toNat := by
  sorry

end CovenMeyerowitz
