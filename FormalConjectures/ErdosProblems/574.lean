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
# Erdős Problem 574

*References:*
- [erdosproblems.com/574](https://www.erdosproblems.com/574)
- [ErSi82] Erdős, P. and Simonovits, M., *Compactness results in extremal graph theory*.
  Combinatorica 2 (1982), 275–288.
- [FNV06] Füredi, Z., Naor, A., and Verstraëte, J., *On the Turán number for the hexagon*.
  Adv. Math. 203 (2006), 476–496.
-/

@[expose] public section

open Filter Topology SimpleGraph

namespace Erdos574

/-- `HasCyc ℓ G` holds if `G` contains a cycle of length `ℓ`. -/
def HasCyc {V : Type*} (ℓ : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Set.InjOn f (Finset.range ℓ) ∧
    ∀ i < ℓ, G.Adj (f i) (f ((i + 1) % ℓ))

/-- `CycFree F G` holds if `G` contains no cycle of length `ℓ ≥ 3` with `ℓ ∈ F`. -/
def CycFree {V : Type*} (F : Set ℕ) (G : SimpleGraph V) : Prop :=
  ∀ ℓ ∈ F, 3 ≤ ℓ → ¬ HasCyc ℓ G

open Classical in
/-- `ex n F` is the maximum number of edges of a simple graph on `n` vertices containing no
cycle of length `ℓ ≥ 3` with `ℓ ∈ F`. -/
noncomputable def ex (n : ℕ) (F : Set ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), CycFree F G ∧ Fintype.card G.edgeSet = m}

/-- The forbidden cycle lengths $\{2k - 1, 2k\}$. -/
def Fk (k : ℕ) : Set ℕ := {2 * k - 1, 2 * k}

/--
Is it true that for every integer $k \ge 2$,
$$\mathrm{ex}(n; \{C_{2k-1}, C_{2k}\}) = (1 + o(1)) \left(\frac{n}{2}\right)^{1 + 1/k}?$$

Asked by Erdős and Simonovits [ErSi82]. The answer is negative; counterexamples for $k = 3$
(and $k = 5$) were given by Lazebnik, Ustimenko, and Woldar, and an alternative construction
for $k = 3$ was given by Füredi, Naor, and Verstraëte [FNV06].
-/
@[category research solved, question, AMS 5,
  formal_proof using lean4 at "https://github.com/rexhaxyz/erdos-574-lean4/blob/main/Erdos574.lean"]
theorem erdos_574 :
    ¬ ∀ k ≥ 2, Tendsto (fun n => (ex n (Fk k) : ℝ) / ((n : ℝ) / 2) ^ (1 + 1 / (k : ℝ)))
      atTop (𝓝 1) := by
  sorry

end Erdos574
