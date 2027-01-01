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
# Uniqueness of minimum-surface integral boxes

For positive volume $n$ and dimension $k\ge 2$, minimize the surface of a box with positive
integer edges and product exactly $n$. Rotgé and Tenenbaum ask whether the minimizing tuple
of edge lengths is unique after arranging its entries in increasing order. They prove
uniqueness in dimension two and report numerical verification for dimensions three through
five and volumes at most $10^8$.

Every edge of a positive integer box of volume $n$ is at most $n$, so a finite tuple type
contains every admissible box. The objective is half the surface, which has the same
minimizers as the surface itself.

*References:*
* J. Rotgé and G. Tenenbaum,
  [On integral boxes of minimal surface](https://arxiv.org/abs/2602.02349),
  Introduction, the question following equation (1.1).
* [OEIS A075777](https://oeis.org/A075777), the three-dimensional exact-volume surface count.
* [OEIS A400004](https://oeis.org/A400004), a related problem allowing volume at least $n$.
* A. Voskresenskii,
  *Dimensional Classification and Higher-Dimensional Non-Uniqueness of Minimum-Surface Integral
  Boxes* (2026),
  https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000241&version=1.
-/

@[expose] public section

namespace Arxiv.«2602.02349»

/-- A finite domain containing every positive integer edge tuple of volume $n$. -/
abbrev SideTuple (n k : ℕ) := Fin k → Fin (n + 1)

/-- Half the surface of a box is the sum of the products of all but one of its edges. -/
def halfSurfaceArea {n k : ℕ} (d : SideTuple n k) : ℕ :=
  ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (d j : ℕ)

/-- Admissible edge tuples are positive, sorted, and have product exactly the given volume. -/
def IsAdmissible {n k : ℕ} (d : SideTuple n k) : Prop :=
  (∀ i, 0 < (d i : ℕ)) ∧ Monotone d ∧ (∏ i, (d i : ℕ)) = n

instance {n k : ℕ} (d : SideTuple n k) : Decidable (IsAdmissible d) := by
  unfold IsAdmissible Monotone
  infer_instance

/-- An admissible tuple minimizes the surface among every admissible tuple of the same volume. -/
def IsMinimizer {n k : ℕ} (d : SideTuple n k) : Prop :=
  IsAdmissible d ∧
    ∀ e : SideTuple n k, IsAdmissible e → halfSurfaceArea d ≤ halfSurfaceArea e

instance {n k : ℕ} (d : SideTuple n k) : Decidable (IsMinimizer d) := by
  unfold IsMinimizer
  infer_instance

/-- Positivity and fixed volume justify the finite upper bound on every edge. -/
@[category API, AMS 11 52]
theorem edge_le_volume {n k : ℕ} (d : Fin k → ℕ)
    (hpos : ∀ i, 0 < d i) (hvol : ∏ i, d i = n) (i : Fin k) : d i ≤ n := by
  calc
    d i ≤ ∏ j, d j :=
      Finset.single_le_prod (fun j _ => hpos j) (Finset.mem_univ i)
    _ = n := hvol

@[category test, AMS 11 52]
theorem unique_unit_square : ∃! d : SideTuple 1 2, IsMinimizer d := by
  unfold ExistsUnique
  decide +kernel

@[category test, AMS 11 52]
theorem unique_unit_cube : ∃! d : SideTuple 1 3, IsMinimizer d := by
  unfold ExistsUnique
  decide +kernel

@[category test, AMS 11 52]
theorem unique_volume_two_cube : ∃! d : SideTuple 2 3, IsMinimizer d := by
  unfold ExistsUnique
  decide +kernel

@[category test, AMS 11 52]
theorem unique_volume_three_cube : ∃! d : SideTuple 3 3, IsMinimizer d := by
  unfold ExistsUnique
  decide +kernel

@[category test, AMS 11 52]
theorem unique_volume_four_cube : ∃! d : SideTuple 4 3, IsMinimizer d := by
  unfold ExistsUnique
  decide +kernel

/-- The sorted volume-four optimizer is the box with edges $1,2,2$. -/
@[category test, AMS 11 52]
theorem volume_four_minimizer : IsMinimizer (n := 4) ![1, 2, 2] := by
  decide +kernel

/-- The box with edges $1,1,4$ has the right volume but a larger surface. -/
@[category test, AMS 11 52]
theorem volume_four_long_box_not_minimal :
    IsAdmissible (n := 4) ![1, 1, 4] ∧ ¬ IsMinimizer (n := 4) ![1, 1, 4] := by
  decide +kernel

/-- Sorting removes the permutation multiplicity of the same box. -/
@[category test, AMS 11 52]
theorem nonsorted_permutation_excluded :
    ¬ IsAdmissible (n := 4) ![2, 1, 2] ∧
      halfSurfaceArea (n := 4) ![2, 1, 2] = halfSurfaceArea (n := 4) ![1, 2, 2] := by
  decide +kernel

/-- Positive edge lengths cannot give a zero-volume box. -/
@[category test, AMS 11 52]
theorem no_zero_volume_cube : ¬ ∃ d : SideTuple 0 3, IsAdmissible d := by
  decide +kernel

/-- The facet formula has the expected values in dimensions two, three, and four. -/
@[category test, AMS 11 52]
theorem small_half_surface_areas :
    halfSurfaceArea (n := 6) ![2, 3] = 5 ∧
      halfSurfaceArea (n := 6) ![1, 2, 3] = 11 ∧
      halfSurfaceArea (n := 2) ![1, 1, 1, 2] = 7 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/--
Is the sorted tuple of edge lengths of a minimum-surface integral box unique for every
positive volume and every dimension at least two? Rotgé and Tenenbaum write:
"We leave this question open for the time being" after discussing uniqueness of $(P_{n,k})$.

The answer is negative. Robert Smith found two distinct sorted minimizers of volume
$3232819590$ in dimension three, $(1183,1617,1690)$ and $(1274,1365,1859)$.
Both have half-surface area $6644911$. See [Section 1](https://certxiv.org/abs/certxiv:2612.00057).
-/
@[category research solved, question, AMS 11 52]
theorem minimum_surface_box_unique :
    ¬ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d := by
  intro h
  obtain ⟨d, _, uniq⟩ := h 3232819590 (by decide) 3 (by decide)
  have bound (e : SideTuple 3232819590 3) (he : IsAdmissible e) :
      6644911 ≤ halfSurfaceArea e := by
    let a := (e 0).val
    let b := (e 1).val
    let c := (e 2).val
    have hab : a ≤ b := he.2.1 (show (0 : Fin 3) ≤ 1 by decide)
    have hbc : b ≤ c := he.2.1 (show (1 : Fin 3) ≤ 2 by decide)
    have vol : a * (b * c) = 3232819590 := by
      simpa only [Fin.prod_univ_three, mul_assoc] using he.2.2
    have area : halfSurfaceArea e = b*c + a*c + a*b := by
      have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
      have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
      have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
      simp [halfSurfaceArea, Fin.sum_univ_three, h0, h1, h2, a, b, c]
    rw [area]
    by_contra small
    have bb := Nat.mul_le_mul_left b hbc
    have hb : b < 2600 := by
      by_contra! hn
      have := Nat.mul_le_mul hn hn
      omega
    have ha : 480 ≤ a := by
      by_contra! hn
      have := Nat.mul_le_mul hn.le (show b*c ≤ 6644911 by omega)
      omega
    have scan : ((List.range 2600).all fun x =>
        if 480 ≤ x ∧ 3232819590 % x = 0 then (List.range 2600).all fun y =>
          if x ≤ y ∧ (3232819590 / x) % y = 0 then
            decide (6644911 ≤ x*y + x*(3232819590 / x / y) + 3232819590 / x)
          else true
        else true) = true := by decide +kernel
    have s := List.all_eq_true.mp scan a (List.mem_range.mpr (by omega))
    have da : 3232819590 % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b*c, vol.symm⟩
    rw [ite_eq_left ⟨ha, da⟩] at s
    have t := List.all_eq_true.mp s b (List.mem_range.mpr hb)
    have db : (b*c) % b = 0 := Nat.mod_eq_zero_of_dvd ⟨c, rfl⟩
    rw [← vol, Nat.mul_div_cancel_left _ (by omega : 0 < a), ite_eq_left ⟨hab, db⟩,
      Nat.mul_div_cancel_left _ (by omega : 0 < b)] at t
    have := of_decide_eq_true t
    omega
  have eq (e : SideTuple 3232819590 3) (he : IsAdmissible e ∧ halfSurfaceArea e = 6644911) :
      e = d := uniq e ⟨he.1, fun f hf => he.2.le.trans (bound f hf)⟩
  have diff := (eq ![1183, 1617, 1690] (by decide +kernel)).trans
    (eq ![1274, 1365, 1859] (by decide +kernel)).symm
  have bad : (1183 : ℕ) = 1274 := congrArg (fun e : SideTuple 3232819590 3 => (e 0).val) diff
  omega

/--
In every dimension $k \ge 3$, there exists a positive volume $n \ge 1$ for which the sorted
minimum-surface integral box is not unique. Proved and formalized in
[PALOMAR-2026-12-25-000241](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000241)
by exhibiting the nine-prime squarefree volume
$$N = 4027 \cdot 6397 \cdot 8101 \cdot 93861839 \cdot 154582871 \cdot 197475821
  \cdot 1829498161 \cdot 2905031119 \cdot 3678506239$$
with two distinct sorted three-dimensional minimizers
$(2208912333333881079941, 2289889341160361544563, 2311118723759292762857)$ and
$(2208700892258189993837, 2291036342632678471331, 2310182802962181785873)$,
and lifting non-uniqueness from dimension $k$ to $k + 1$ by adjoining any prime $p > n$ via the
surface lower-bound inequality $S_{k+1}(n p) \ge n + p S_k(n)$.
-/
@[category research solved, AMS 11 52,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000241&version=1"]
theorem minimum_surface_box_unique.variants.ge_three :
    ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ ¬ ∃! d : SideTuple n k, IsMinimizer d := by
  sorry

end Arxiv.«2602.02349»
