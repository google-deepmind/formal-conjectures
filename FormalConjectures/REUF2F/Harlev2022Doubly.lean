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
# The Doubly Stochastic Single Eigenvalue Problem: A Computational Approach

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Amit Harlev, Charles R. Johnson, and Derek Lim.
Origin: [William & Mary REU](https://arxiv.org/pdf/1911.07353v2).
Reference: A. Harlev, C. R. Johnson, and D. Lim, *The doubly stochastic single eigenvalue problem:
a computational approach*, Experimental Mathematics **31** (2022), no. 3, 936–945;
arXiv:1908.03647v2.
-/

@[expose] public section

namespace REUF2F.Harlev2022Doubly
/-- **Conjecture 2.7** (Boundary Conjecture). Every boundary point of the union of doubly
stochastic spectra is attained by a convex combination of at most two permutation matrices. -/
@[category research open, AMS 15]
theorem conjecture_2_7 (n : ℕ) (hn : 0 < n) (z : ℂ)
    (hz : z ∈ frontier {w : ℂ | ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A ∈ doublyStochastic ℝ (Fin n) ∧
        w ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))}) :
    ∃ σ τ : Equiv.Perm (Fin n), ∃ t ∈ Set.Icc (0 : ℝ) 1,
      z ∈ spectrum ℂ (t • σ.permMatrix ℂ + (1 - t) • τ.permMatrix ℂ) := by
  sorry

end REUF2F.Harlev2022Doubly
