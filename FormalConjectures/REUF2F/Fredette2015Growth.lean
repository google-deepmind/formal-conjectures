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
# Growth functions of finitely generated algebras

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Eric Fredette, Dan Kubala, Eric Nelson, Kelsey Wells, and Harold W. Ellingsen, Jr.
Origin: [SUNY Potsdam-Clarkson REU 2012](https://people.clarkson.edu/~ctamon/reu/reu-papers.html).
Reference: E. Fredette, D. Kubala, E. Nelson, K. Wells, and H. W. Ellingsen, Jr., *Growth
functions of finitely generated algebras*, Involve **8** (2015), 71-74;
doi:10.2140/involve.2015.8.71.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Fredette2015Growth
open Finset

open scoped Classical in
/-- The number of normal words of length at most `n` (p. 71). Letters `false` and `true` are
the two free generators, and by the p. 71 basis convention this is the growth function of the
monomial quotient. -/
def growthFunction (relations : Finset (List Bool)) (n : ℕ) : ℕ :=
  #{w ∈ (List.finite_length_le Bool n).toFinset | ∀ r ∈ relations, ¬r <:+: w}

/-- **Final conjecture** (p. 74). The upper bound for polynomial growth degree is attained for
every maximal defining-word length `d + 1` with `d ≥ 2`.

Polynomial growth degree means asymptotic order, not equality to one polynomial at every
argument. -/
@[category research open, AMS 16]
theorem sharp_growth_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ relations : Finset (List Bool),
      (∀ r ∈ relations, r.length ≤ d + 1) ∧
      (∃ r ∈ relations, r.length = d + 1) ∧
      Asymptotics.IsTheta Filter.atTop
        (fun n : ℕ ↦ (growthFunction relations n : ℝ))
        (fun n : ℕ ↦ (n : ℝ) ^
          ((∑ k ∈ d.divisors, Nat.totient k * 2 ^ (d / k)) / d)) := by
  sorry

end REUF2F.Fredette2015Growth
