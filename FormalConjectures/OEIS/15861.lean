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
public import FormalConjectures.Arxiv.«2609.04980».ErdosSierpinskiGeneralized

/-!
# Infinitely many integers with $\sigma(k) = \sigma(k + 3)$

Let $\sigma(k)$ denote the sum of the positive divisors of $k$. OEIS A015861 lists the positive
integers $k$ for which $\sigma(k) = \sigma(k + 3)$, beginning with $382, 8922, 11935, \dots$.
It is an open problem whether there are infinitely many such integers.

*References:*
- [A015861](https://oeis.org/A015861)
- [FL26] Amirali Fatehizadeh and Florian Luca,
  *On the Divisibility Relation $\sigma(n) \mid \sigma(n + h)$ and a Generalized Erdős–Sierpiński
  Conjecture*, [arXiv:2609.04980](https://arxiv.org/abs/2609.04980).
-/

@[expose] public section

namespace OeisA15861

open ArithmeticFunction

@[category test, AMS 11]
theorem sigma_382_eq_sigma_385 : sigma 1 382 = sigma 1 385 := by
  decide

@[category test, AMS 11]
theorem sigma_1_ne_sigma_4 : sigma 1 1 ≠ sigma 1 4 := by
  decide

/--
Conjecture: There are infinitely many positive integers $k$ such that
$\sigma(k) = \sigma(k + 3)$, where $\sigma(k) = \sum_{d \mid k} d$ is the sum of the positive
divisors of $k$.
This is the case $h = 3$, $k = 1$ of the generalized conjecture of
[Fatehizadeh and Luca](https://arxiv.org/abs/2609.04980), and is derived here from
that open conjecture.
-/
@[category API, AMS 11]
theorem conjecture : Set.Infinite {k : ℕ | 0 < k ∧ sigma 1 k = sigma 1 (k + 3)} := by
  have h := Arxiv.«2609.04980».generalized_erdos_sierpinski 3 1 (by norm_num) (by norm_num)
  refine h.mono ?_
  intro k hk
  exact ⟨hk.1, by simpa using hk.2.symm⟩

end OeisA15861
