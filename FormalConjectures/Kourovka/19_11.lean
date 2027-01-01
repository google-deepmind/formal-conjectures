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
# Conjecture 19.11

by E. Bertram

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v51), Problem 19.11.

- [Py92] L. Pyber, *Finite groups have many conjugacy classes*,
  J. London Math. Soc. (2), 46, no. 2 (1992), 239–249.
- [BMT17] B. Baumeister, A. Maróti and H. P. Tong-Viet, *Finite groups have more conjugacy
  classes*, Forum Math., 29, no. 2 (2017), 259–275.
-/

@[expose] public section

namespace Kourovka.«19.11»

/--
Does there exist a constant $c$ such that the number of conjugacy classes in a finite group $G$
is always at least $c\log_{2}|G|$?

The constant is required to be positive: the bound is trivial for $c \leqslant 0$.

The Editors' comment of 2021 in the notebook gives two weaker bounds. For some absolute
$\varepsilon>0$, every finite group $G$ of order at least $3$ has at least
$\varepsilon\log_{2}|G|/(\log_{2}\log_{2}|G|)^{8}$ conjugacy classes [Py92].
For every $\varepsilon>0$ there exists $\delta>0$ such that every finite
group $G$ of order at least $3$ has at least
$\delta\log_{2}|G|/(\log_{2}\log_{2}|G|)^{3+\varepsilon}$ conjugacy classes [BMT17].
-/
@[category research open, question, AMS 20]
theorem kourovka_19_11 :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : Type) (_ : Group G), Finite G →
      c * Real.logb 2 (Nat.card G : ℝ) ≤ (Nat.card (ConjClasses G) : ℝ) := by
  sorry

end Kourovka.«19.11»
