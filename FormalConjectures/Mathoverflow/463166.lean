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
# Log-concavity of a sequence defined by compositions

*References:*
- [Jesper M. Moller, MathOverflow 463166](https://mathoverflow.net/questions/463166)
-/

@[expose] public section

namespace Mathoverflow463166

/--
For a positive integer $m$ and a prime power $q$, sum over all ordered compositions
$c=(c_1,\ldots,c_k)$ of $m$ into positive parts. Put $[t]_q!=\prod_{i=1}^t(1+q+\cdots+q^{i-1})$.
Write $b(c)=\sum_i\binom{c_i}{2}$ and
$$S(d)=\sum_c (-1)^{m-k}\frac{[m]_q!}{\prod_i[c_i]_q!}
q^{b(c)}\binom{q^{\binom m2-b(c)}}{d}.$$
Is the sequence $S(0),S(1),\ldots$ always log-concave, that is,
$S(d-1)S(d+1)\le S(d)^2$ for all $d\ge 1$?
-/
@[category research open, question, AMS 5]
theorem compositions_log_concave :
    ∀ m q : ℕ, 0 < m → IsPrimePow q →
      let fac := fun t : ℕ ↦ ∏ i ∈ Finset.Icc 1 t, ∑ j ∈ Finset.range i, q ^ j
      let S := fun d : ℕ ↦ ∑ c : Composition m,
        let b := (c.blocks.map fun t ↦ t.choose 2).sum
        (-1 : ℚ) ^ (m - c.length) *
          ((fac m : ℚ) / (c.blocks.map fac).prod) *
          (q : ℚ) ^ b * ((q ^ (m.choose 2 - b)).choose d : ℕ)
      ∀ d : ℕ, 1 ≤ d → S (d - 1) * S (d + 1) ≤ S d ^ 2 := by
  sorry

end Mathoverflow463166
