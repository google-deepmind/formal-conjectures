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
# Problem 21.73

by S. Kohl

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.73.
-/

@[expose] public section

namespace Kourovka.«21.73»

open ClassTransposition

/--
Is the conjugacy problem in $\mathrm{CT}(\mathbb{Z})$ algorithmically decidable?

Elements of $\mathrm{CT}(\mathbb{Z})$ are given as finite products of class transpositions,
coded by lists of quadruples $(r_1, m_1, r_2, m_2)$. The conjugacy problem is decidable if there
is an algorithm which, given two valid lists, decides whether the elements they represent are
conjugate in $\mathrm{CT}(\mathbb{Z})$.
-/
@[category research open, question, AMS 3 20]
theorem kourovka_21_73 :
    ComputablePred fun p : List CTCode × List CTCode =>
      IsValidList p.1 ∧ IsValidList p.2 ∧
        ∃ h ∈ CT, h * evalCodes p.1 * h⁻¹ = evalCodes p.2 := by
  sorry

end Kourovka.«21.73»
