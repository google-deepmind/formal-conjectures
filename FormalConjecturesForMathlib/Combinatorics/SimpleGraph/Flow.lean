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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Nowhere-zero flows on simple graphs

This file defines nowhere-zero $k$-flows on finite simple graphs using the orientation-free
skew-symmetric integer formulation: a function $f : V \to V \to \mathbb{Z}$ that is
skew-symmetric ($f(u, v) = -f(v, u)$), supported on the edges of $G$, satisfies
$0 < |f(u, v)| < k$ on every edge, and obeys Kirchhoff's conservation law
$\sum_{u \in V} f(v, u) = 0$ at every vertex $v$.

Choosing an orientation of each edge according to the sign of $f(u, v)$ recovers the standard
directed definition with edge values in $\{1, \dots, k - 1\}$.

## References

* W. T. Tutte, *A contribution to the theory of chromatic polynomials*, Canad. J. Math. 6 (1954),
  80–91.
* R. Diestel, *Graph Theory*, Chapter 6 (Flows).
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- A skew-symmetric integer function `f : V → V → ℤ` is a **nowhere-zero `k`-flow** on a finite
simple graph `G` if it vanishes on non-edges, takes nonzero values strictly bounded in absolute
value by `k` on every edge, and satisfies Kirchhoff's flow conservation law at every vertex. -/
structure IsNowhereZeroFlow (G : SimpleGraph V) (k : ℕ) (f : V → V → ℤ) : Prop where
  /-- Flow values are antisymmetric: reversing an edge negates the flow. -/
  skew : ∀ u v, f u v = -f v u
  /-- Flow is supported on the edges of `G`. -/
  support : ∀ u v, ¬ G.Adj u v → f u v = 0
  /-- Flow is nonzero on every edge of `G`. -/
  ne_zero : ∀ u v, G.Adj u v → f u v ≠ 0
  /-- On every edge of `G`, the flow magnitude is strictly less than `k`. -/
  abs_lt : ∀ u v, G.Adj u v → |f u v| < k
  /-- Kirchhoff's conservation law: net flow out of every vertex is zero. -/
  conservation : ∀ v, ∑ u : V, f v u = 0

/-- A finite simple graph `G` **has a nowhere-zero `k`-flow** if there exists a function
`f : V → V → ℤ` satisfying `G.IsNowhereZeroFlow k f`. -/
def HasNowhereZeroFlow (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → V → ℤ, G.IsNowhereZeroFlow k f

/-- A nowhere-zero `k`-flow vanishes on the diagonal. -/
lemma IsNowhereZeroFlow.diag {G : SimpleGraph V} {k : ℕ} {f : V → V → ℤ}
    (hf : G.IsNowhereZeroFlow k f) (v : V) : f v v = 0 :=
  hf.support v v (G.loopless.irrefl v)

/-- Monotonicity of `IsNowhereZeroFlow` in `k`. -/
lemma IsNowhereZeroFlow.mono {G : SimpleGraph V} {k m : ℕ} {f : V → V → ℤ}
    (hf : G.IsNowhereZeroFlow k f) (hkm : k ≤ m) : G.IsNowhereZeroFlow m f where
  skew := hf.skew
  support := hf.support
  ne_zero := hf.ne_zero
  abs_lt u v huv := lt_of_lt_of_le (hf.abs_lt u v huv) (Int.ofNat_le.mpr hkm)
  conservation := hf.conservation

/-- Monotonicity of `HasNowhereZeroFlow` in `k`: if `G` has a nowhere-zero `k`-flow and `k ≤ m`,
then `G` has a nowhere-zero `m`-flow. -/
theorem HasNowhereZeroFlow.mono {G : SimpleGraph V} {k m : ℕ}
    (h : G.HasNowhereZeroFlow k) (hkm : k ≤ m) : G.HasNowhereZeroFlow m :=
  let ⟨f, hf⟩ := h
  ⟨f, hf.mono hkm⟩

/-- Negating a nowhere-zero `k`-flow yields another nowhere-zero `k`-flow. -/
lemma IsNowhereZeroFlow.neg {G : SimpleGraph V} {k : ℕ} {f : V → V → ℤ}
    (hf : G.IsNowhereZeroFlow k f) : G.IsNowhereZeroFlow k (fun u v => -f u v) where
  skew u v := by simp [hf.skew u v]
  support u v huv := by simp [hf.support u v huv]
  ne_zero u v huv := neg_ne_zero.mpr (hf.ne_zero u v huv)
  abs_lt u v huv := by simpa [abs_neg] using hf.abs_lt u v huv
  conservation v := by simp [Finset.sum_neg_distrib, hf.conservation v]

/-- The empty graph vacuously admits a nowhere-zero `k`-flow for every `k`. -/
theorem hasNowhereZeroFlow_bot (k : ℕ) : (⊥ : SimpleGraph V).HasNowhereZeroFlow k :=
  ⟨fun _ _ => 0, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => h.elim, fun _ _ h => h.elim,
    fun _ => Finset.sum_const_zero⟩

end SimpleGraph
