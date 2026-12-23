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
# Conjecture 14.53

by L. Lévai, L. Pyber

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.53.
-/

@[expose] public section

namespace Kourovka.«14.53»

/--
Conjecture: Let $G$ be a profinite group such that the set of solutions of the equation $x^{n}=1$
has positive Haar measure. Then $G$ has an open subgroup $H$ and an element $t$ such that all
elements of the coset $tH$ have order dividing $n$.

This is true in the case $n=2$. This is also proved for $n=3$ (A. Abdollahi, M. S. Malekan, Adv.
Group Theory Appl., 13 (2022), 71–81). Significant progress was obtained in (S. Kionke, N. Otmen, T.
Toti, M. Vannacci, T. Weigel, Preprint, 2025, https://arxiv.org/abs/2507.19086).
-/
@[category research open, AMS 20]
theorem kourovka_14_53 :
    ∀ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
      (_ : MeasurableSpace G) (_ : BorelSpace G) (n : ℕ), 0 < n →
        0 < MeasureTheory.Measure.haar {x : G | x ^ n = 1} →
          ∃ (H : Subgroup G) (t : G), IsOpen (H : Set G) ∧ ∀ h ∈ H, (t * h) ^ n = 1 := by
  sorry

end Kourovka.«14.53»
