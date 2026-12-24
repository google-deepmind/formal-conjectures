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
# Erdős Problem 555

*References:*
- [erdosproblems.com/555](https://www.erdosproblems.com/555)
- [ChGr75] Chung, F. R. K. and Graham, R. L., *On multicolor Ramsey numbers for complete bipartite
  graphs*. Journal of Combinatorial Theory, Series B **18** (1975), 164-169.
-/

@[expose] public section

namespace Erdos555

/-- A symmetric edge-colouring of the complete graph on $m$ vertices with $k$ colours. -/
structure EdgeColoring (m k : ℕ) where
  color : Fin m → Fin m → Fin k
  symm : ∀ u v : Fin m, color u v = color v u

/-- The adjacency relation of the cycle $C_{2n}$ on vertices $0,\ldots,2n-1$. -/
def EvenCycleAdj (n : ℕ) (u v : Fin (2 * n)) : Prop :=
  (u.val + 1) % (2 * n) = v.val ∨ (v.val + 1) % (2 * n) = u.val

/-- A monochromatic copy of a graph with adjacency predicate `Adj`. -/
def ContainsMonochromaticCopy {v m k : ℕ}
    (Adj : Fin v → Fin v → Prop) (χ : EdgeColoring m k) : Prop :=
  ∃ emb : Fin v → Fin m,
    Function.Injective emb ∧
      ∃ c : Fin k,
        ∀ a b : Fin v, Adj a b → χ.color (emb a) (emb b) = c

/-- The natural number $r$ is the Ramsey number $R_k(C_{2n})$, where $n\geq 2$. -/
def IsEvenCycleRamseyNumber (k n r : ℕ) : Prop :=
  2 ≤ n ∧
    IsLeast
      {m : ℕ |
        ∀ χ : EdgeColoring m k, ContainsMonochromaticCopy (EvenCycleAdj n) χ}
      r

/-- A function giving $R_k(C_{2n})$ for every $k\geq 1$ and $n\geq 2$. -/
def EvenCycleRamseyFunction (R : ℕ → ℕ → ℕ) : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 2 ≤ n → IsEvenCycleRamseyNumber k n (R k n)

def erdos_555.answer : ℕ → ℕ → ℕ := sorry

/--
Let $R_k(G)$ be the least $m$ such that every $k$-colouring of the edges of $K_m$ contains a
monochromatic copy of $G$. Determine $R_k(C_{2n})$.
-/
@[category research open, question value, AMS 5]
theorem erdos_555 : EvenCycleRamseyFunction erdos_555.answer := by
  sorry

/--
Chung and Graham [ChGr75, Corollary 1]: $R_k(C_4) \le k^2 + k + 1$ for $k \ge 2$. That is, for
every $m \ge k^2 + k + 1$, every $k$-colouring of the edges of $K_m$ contains a monochromatic
$C_4$. The problem page states the bound for all $k$, but it fails for $k = 1$, since
$R_1(C_4) = 4$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000142&version=1"]
theorem erdos_555.variants.chung_graham (k : ℕ) (hk : 2 ≤ k) (m : ℕ) (hm : k ^ 2 + k + 1 ≤ m)
    (χ : EdgeColoring m k) : ContainsMonochromaticCopy (EvenCycleAdj 2) χ := by
  sorry

end Erdos555
