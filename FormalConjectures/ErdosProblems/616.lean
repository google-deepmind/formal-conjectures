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
# Erdős Problem 616

*References:*
- [erdosproblems.com/616](https://www.erdosproblems.com/616)
- [EHT91] Erdős, Paul and Hajnal, András and Tuza, Zsolt, Local constraints ensuring small
  representing sets. J. Combin. Theory Ser. A (1991), 78-84.
-/

@[expose] public section

namespace Erdos616

open Filter Asymptotics

def erdos_616.answer : ℕ → ℕ∞ := sorry

/--
Let $r\geq 3$. For an $r$-uniform hypergraph $G$ let $\tau(G)$ denote the covering number (or
transversal number), the minimum size of a set of vertices which includes at least one from each
edge in $G$. Determine the best possible $t$ such that, if $G$ is an $r$-uniform hypergraph $G$
where every subgraph $G'$ on at most $3r-3$ vertices has $\tau(G')\leq 1$, we have $\tau(G)\leq t$.
-/
@[category research open, question value, AMS 5]
theorem erdos_616 :
    ∀ r : ℕ, 3 ≤ r → Hypergraph.localTransversalBound r (3 * r - 3) 1 = erdos_616.answer r := by
  sorry

/--
Erdős, Hajnal, and Tuza [EHT91] proved that the covering bound satisfies
$t(r) \leq \lceil \frac{1}{5}r \rceil$ for all $r \geq 3$.
-/
@[category research solved, AMS 5]
theorem erdos_616.variants.upper_bound :
    ∀ r : ℕ, 3 ≤ r → Hypergraph.localTransversalBound r (3 * r - 3) 1 ≤ (((r + 4) / 5 : ℕ) : ℕ∞) :=
  fun _ hr ↦ Hypergraph.localTransversalBound_le_add_four_div_five hr

/--
Erdős, Hajnal, and Tuza [EHT91] proved that the covering bound satisfies
$\lfloor \frac{3}{16}r \rfloor + 1 \leq t(r)$ for all $r \geq 3$, attaining
$\frac{3}{16}r + \frac{7}{8}$ whenever $r \equiv 6 \pmod{16}$.
-/
@[category research solved, AMS 5]
theorem erdos_616.variants.lower_bound :
    ∀ r : ℕ, 3 ≤ r →
      (((3 * r) / 16 + 1 : ℕ) : ℕ∞) ≤ Hypergraph.localTransversalBound r (3 * r - 3) 1 :=
  fun _ hr ↦ Hypergraph.localTransversalBound_ge_div_sixteen_add_one hr

/-- For $r \geq 3$, the extremal parameter at threshold $3r - 3$ is finite. -/
@[category test, AMS 5]
theorem localTransversalBound_lt_top :
    ∀ r : ℕ, 3 ≤ r → Hypergraph.localTransversalBound r (3 * r - 3) 1 < ⊤ :=
  fun r hr ↦ lt_of_le_of_lt (erdos_616.variants.upper_bound r hr)
    (ENat.natCast_lt_top ((r + 4) / 5))

/--
For $r \geq 1$ and local vertex threshold $v < 2r$, pairwise disjoint $r$-edges witness that no
finite global transversal bound exists.
-/
@[category test, AMS 5]
theorem erdos_616.variants.below_two_mul :
    ∀ r v : ℕ, 1 ≤ r → v < 2 * r → Hypergraph.localTransversalBound r v 1 = ⊤ :=
  fun _ _ hr hv ↦ Hypergraph.localTransversalBound_eq_top_of_lt_two_mul hr hv

/-- The Erdős Problem 616 extremal parameter $t(r)$ is nondecreasing for $r \geq 3$. -/
@[category test, AMS 5]
theorem erdos_616.variants.mono :
    ∀ {r₁ r₂ : ℕ}, 3 ≤ r₁ → r₁ ≤ r₂ →
      Hypergraph.localTransversalBound r₁ (3 * r₁ - 3) 1 ≤
        Hypergraph.localTransversalBound r₂ (3 * r₂ - 3) 1 := by
  intro r₁ r₂ hr₁ h
  induction h with
  | refl => exact le_rfl
  | @step m hm ih =>
    have h1 := Hypergraph.localTransversalBound_step_four (r := m) (v := 3 * m - 3)
      (hr₁.trans hm) le_rfl
    have h2 := Hypergraph.localTransversalBound_anti_v (r := m + 1) (a := 1)
      (v₁ := 3 * (m + 1) - 3) (v₂ := 3 * m - 3 + 4) (by omega)
    exact ih.trans (h1.trans h2)

/-- For $3 \leq r \leq 5$, the upper and lower bounds of [EHT91] coincide at $1$. -/
@[category test, AMS 5]
theorem erdos_616.variants.eq_one :
    ∀ r : ℕ, 3 ≤ r → r ≤ 5 → Hypergraph.localTransversalBound r (3 * r - 3) 1 = 1 :=
  fun r h1 h2 ↦ le_antisymm
    ((erdos_616.variants.upper_bound r h1).trans (by exact_mod_cast (by omega : (r + 4) / 5 ≤ 1)))
    (le_trans (show (1 : ℕ∞) ≤ (((3 * r) / 16 + 1 : ℕ) : ℕ∞) by
        exact_mod_cast (by omega : 1 ≤ (3 * r) / 16 + 1))
      (erdos_616.variants.lower_bound r h1))

/-- For $6 \leq r \leq 10$, the upper and lower bounds of [EHT91] coincide at $2$. -/
@[category test, AMS 5]
theorem erdos_616.variants.eq_two :
    ∀ r : ℕ, 6 ≤ r → r ≤ 10 → Hypergraph.localTransversalBound r (3 * r - 3) 1 = 2 :=
  fun r h1 h2 ↦ le_antisymm
    ((erdos_616.variants.upper_bound r (by omega)).trans
      (by exact_mod_cast (by omega : (r + 4) / 5 ≤ 2)))
    (le_trans (show (2 : ℕ∞) ≤ (((3 * r) / 16 + 1 : ℕ) : ℕ∞) by
        exact_mod_cast (by omega : 2 ≤ (3 * r) / 16 + 1))
      (erdos_616.variants.lower_bound r (by omega)))

end Erdos616
