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
# Problem 16.110

by V. E. Shpilrain

The problem is attributed to I. Kapovich and P. Schupp.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.110.
- V. Shpilrain, [Automorphic orbits in free groups](https://arxiv.org/abs/2510.00889),
  *Automorphic orbits in free groups: recent progress*, Section 5.
-/

@[expose] public section

namespace Kourovka.«16.110»

/-- The cyclic length of an element of a free group: the length of the word obtained by
cyclically reducing its reduced word in the standard free basis. -/
def cyclicLength {n : ℕ} (w : FreeGroup (Fin n)) : ℕ :=
  (FreeGroup.reduceCyclically w.toWord).length

/--
For a free group $F_n$ of finite rank, is there an algorithm which, given two elements $u, v$,
decides whether the cyclic length of $\varphi(u)$ equals the cyclic length of $\varphi(v)$ for
every automorphism $\varphi$ of $F_n$?

Elements are given as finite words in the free generators and their inverses. The answer is
known to be positive for $n = 2$ (D. Lee, 2007).
-/
@[category research open, question, AMS 3 20]
theorem kourovka_16_110 :
    ∀ n : ℕ, 1 ≤ n →
      ComputablePred (fun uv : List (Fin n × Bool) × List (Fin n × Bool) =>
        ∀ φ : MulAut (FreeGroup (Fin n)),
          cyclicLength (φ (FreeGroup.mk uv.1)) = cyclicLength (φ (FreeGroup.mk uv.2))) := by
  sorry

/-- The identity has cyclic length zero. -/
@[category test, AMS 20]
theorem cyclicLength_one (n : ℕ) : cyclicLength (1 : FreeGroup (Fin n)) = 0 := by
  simp [cyclicLength]

/-- Every free generator has cyclic length one. -/
@[category test, AMS 20]
theorem cyclicLength_of {n : ℕ} (i : Fin n) : cyclicLength (FreeGroup.of i) = 1 := by
  simp [cyclicLength, FreeGroup.toWord_of]

end Kourovka.«16.110»
