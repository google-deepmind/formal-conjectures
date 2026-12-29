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
# Mathoverflow 515241

Can arbitrarily large Latin squares have bounded rank?

For each $n$, let $r(n)$ be the minimum rank, as a real matrix, of an $n \times n$ Latin square
with entries $1, \dots, n$. It is known that $r(2^k) \le k + 1$.

*References:*
- [mathoverflow/515241](https://mathoverflow.net/questions/515241)
-/

@[expose] public section

open Matrix

namespace Mathoverflow515241

/--
An $n \times n$ Latin square: each row and each column contains every symbol of `Fin n`
exactly once.
-/
def IsLatinSquare {n : ℕ} (L : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  (∀ i, Function.Bijective (L i)) ∧ (∀ j, Function.Bijective (fun i => L i j))

/--
Are there arbitrarily large $n$ for which the minimum rank of an $n \times n$ Latin square is
bounded by a constant? Equivalently, does there exist $C$ such that for arbitrarily large $n$
some $n \times n$ Latin square, viewed as a real matrix, has rank at most $C$?
-/
@[category research open, question, AMS 5 15]
theorem mathoverflow_515241 :
    ∃ C : ℕ, ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∃ L : Matrix (Fin n) (Fin n) (Fin n),
      IsLatinSquare L ∧ (L.map (fun x : Fin n => ((x : ℕ) + 1 : ℝ))).rank ≤ C := by
  sorry

end Mathoverflow515241
