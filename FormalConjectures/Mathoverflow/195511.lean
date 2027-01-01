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
# Mathoverflow 195511: Arbitrarily many cubic fields unramified outside $\{p, \infty\}$

There are at most $2^{|S|+1}$ quadratic fields unramified outside a finite set $S$ of primes.
Is the number of degree $d$ extensions $K/\mathbb{Q}$ unramified outside $S$ bounded in terms of
$|S|$ and $d$ only? In particular, as $p$ varies, can there be arbitrarily many cubic fields
unramified outside $\{p, \infty\}$? A cubic field unramified outside $\{p, \infty\}$ is one whose
discriminant is $\pm p^k$ for some $k$.

*References:*
- [mathoverflow/195511](https://mathoverflow.net/questions/195511)
-/

@[expose] public section

namespace Mathoverflow195511

open NumberField

/-- The cubic fields inside a fixed algebraic closure of $\mathbb{Q}$ that are unramified
outside $\{p, \infty\}$, i.e. in which every prime $q \neq p$ is unramified. -/
def cubicFieldsUnramifiedOutside (p : ℕ) :
    Set (IntermediateField ℚ (AlgebraicClosure ℚ)) :=
  {K | Module.finrank ℚ K = 3 ∧
    ∀ q : ℕ, q.Prime → q ≠ p → Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(q : ℤ)})}

/-- As $p$ varies, can there be arbitrarily many cubic fields unramified outside
$\{p, \infty\}$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_195511 :
    ∀ M : ℕ, ∃ p : ℕ, p.Prime ∧ M ≤ (cubicFieldsUnramifiedOutside p).ncard := by
  sorry

end Mathoverflow195511
