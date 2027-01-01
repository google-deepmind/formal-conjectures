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
# Flat Cyclotomic Polynomials: A New Approach

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Sam Elder.
Origin: [University of Minnesota Duluth REU 2009](https://www.d.umn.edu/~jgallian/progbib.html).
Reference: S. Elder, *Flat cyclotomic polynomials: a new approach*, preprint (2012), 52 pp.;
arXiv:1207.5811v1.
-/

@[expose] public section

namespace REUF2F.Elder2012Flat
/-- **Conjecture 8**. A cyclotomic polynomial indexed by five distinct odd primes has a
coefficient of absolute value greater than one, so it is not flat. -/
@[category research open, AMS 11 12]
theorem conjecture_8 (p q r s t : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hpodd : 2 < p) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) :
    ∃ k : ℕ, 1 < |(Polynomial.cyclotomic (p * q * r * s * t) ℤ).coeff k| := by
  sorry

end REUF2F.Elder2012Flat
