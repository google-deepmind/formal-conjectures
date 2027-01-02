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
# Conjecture 20.58

by V. D. Mazurov and A. V. Vasil'ev

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.58.
-/

@[expose] public section

namespace Kourovka.«20.58»

open ElementSpectrum

/--
Let $\omega(G)$ denote the set of element orders of a finite group $G$. A finite group $G$ is
said to be recognizable (by spectrum) if every finite group $H$ with
$\omega(H) = \omega(G)$ is isomorphic to $G$.

Is it true that there is a nonabelian simple group $L$ such that for every $n$ there is a
recognizable group whose socle is the $k$-th direct power of $L$ for some $k \geqslant n$?

This is Problem 20.58(b). Part (a), which allows the simple group to depend on $n$, has been
answered affirmatively.
-/
@[category research open, question, AMS 20]
theorem kourovka_20_58b :
    ∃ (L : Type) (_ : Group L), Finite L ∧ IsSimpleGroup L ∧
      (∃ a b : L, a * b ≠ b * a) ∧
      ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧
        ∃ (G : Type) (_ : Group G), Finite G ∧ RecognizableBySpectrum G ∧
          Nonempty (socle G ≃* (Fin k → L)) := by
  sorry

end Kourovka.«20.58»
