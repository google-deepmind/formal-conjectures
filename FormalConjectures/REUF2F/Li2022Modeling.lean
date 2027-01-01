/-
Copyright 2027 The Formal Conjectures Authors.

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
# Modeling Random Walks to Infinity on Primes in Z[sqrt(2)]

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Bencheng Li, Steven J. Miller, Tudor Popescu, Daniel Sarnecki, and
Nawapan Wattanawanichkul.
Origin: [Polymath Jr. 2020](https://ploynawapan.github.io/talks/2020-09-01-talk-4).
Reference: B. Li, S. J. Miller, T. Popescu, D. Sarnecki, and N. Wattanawanichkul, *Modeling
random walks to infinity on primes in Z[sqrt(2)]*, J. Integer Seq. **25** (2022),
Article 22.6.1, 21 pp.
-/

@[expose] public section

namespace REUF2F.Li2022Modeling
/-- **Conjecture 22** (preprint Conjecture 4.1). No bounded-step walk on primes of `ℤ[√2]` has
unbounded range in the Euclidean coefficient plane `(a, b)`.

Primes are the irreducible elements of this UFD; no fixed start, quadrant, increasing-radius or
bounded-strip restriction is imposed. -/
@[category research open, AMS 11 60]
theorem conjecture_22 (k : ℕ) (hk : 0 < k) :
    let point : Zsqrtd 2 → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![(z.re : ℝ), (z.im : ℝ)]
    ¬∃ w : ℕ → Zsqrtd 2,
      (∀ n, Irreducible (w n)) ∧
      (∀ n, dist (point (w n)) (point (w (n + 1))) ≤ (k : ℝ)) ∧
      ¬Bornology.IsBounded (Set.range (fun n ↦ point (w n))) := by
  sorry

end REUF2F.Li2022Modeling
