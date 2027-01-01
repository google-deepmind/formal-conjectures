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
# Maximal scattered subspaces from trace-zero graphs

* D. Bartoli, A. Giannoni, G. Marino and A. Neri,
  [An infinite family of non-extendable MRD codes](https://arxiv.org/abs/2603.27748),
  Section 5, question (ii).
-/

@[expose] public section

namespace Arxiv.«2603.27748»

variable (K E : Type) [Field K] [Field E] [Algebra K E]

/-- Each line over $E$ meets the subspace in dimension at most one over $K$.
Equivalently, every multiple of a nonzero member that lies in the subspace
is already a base-field multiple. -/
def IsScattered (U : Submodule K (E × E)) : Prop :=
  ∀ v ∈ U, v ≠ 0 → ∀ a : E, a • v ∈ U → ∃ b : K, b • v = a • v

/-- Subspaces inherit scatteredness. -/
@[category test, AMS 51]
theorem scattered_of_le {U V : Submodule K (E × E)} (h : U ≤ V)
    (hV : IsScattered K E V) : IsScattered K E U := by
  intro v hv hv₀ a ha
  exact hV v (h hv) hv₀ a (h ha)

/-- The graph on the trace-zero hyperplane. The second exponent uses inverse
Frobenius, specialising to the fourth Frobenius power in degree five. -/
noncomputable def traceGraph (δ : E) : Set (E × E) :=
  let q := Nat.card K
  let m := Module.finrank K E
  {v | Algebra.trace K E v.1 = 0 ∧ v.2 = v.1 ^ q + δ * v.1 ^ (q ^ (m - 1))}

/-- [Bartoli et al., §5(ii)](https://arxiv.org/pdf/2603.27748#page=27), for odd base
order as in §3 and odd extension degree at least five. If the norm-one trace graph
is scattered, is it maximal among scattered subspaces? By Theorem 2.8 and
Corollary 2.11 this asks whether the associated MRD code is non-extendable. -/
@[category research open, question, AMS 5 51 94]
theorem scattered_trace_maximal :
    ∀ (F L : Type) [Field F] [Field L] [Algebra F L] [Finite F] [Finite L],
      Odd (Nat.card F) → Odd (Module.finrank F L) → 5 ≤ Module.finrank F L →
      ∀ δ : L, Algebra.norm F δ = 1 →
      ∀ U : Submodule F (L × L), (U : Set (L × L)) = traceGraph F L δ →
      IsScattered F L U →
      ∀ V : Submodule F (L × L), U ≤ V → IsScattered F L V → V = U := by
  sorry

end Arxiv.«2603.27748»
