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
# Halving lines in the plane

For even $n$, let $h(n)$ be the maximum number of halving lines determined by $n$ points
in the plane with no three collinear. In the notation of [ELSS73, Definition 4.4],
$h(2m) = e_m$.

*References:*
- [ELSS73](https://users.renyi.hu/~p_erdos/1973-07.pdf#page=7)
  P. Erdős, L. Lovász, A. Simmons and E. G. Straus, *Dissection graphs of planar point sets*,
  in *A Survey of Combinatorial Theory* (1973), 139–149, §§4–5.
- [Gu26](https://hexagonmath.org/2612.02442) Q. Gu, *Almost-linear upper bounds for halving
  lines and planar $k$-sets*, Hexagon 2612.02442 (2026).
-/

@[expose] public section

namespace Halving

open Filter
open scoped Asymptotics Topology

/-- A point in the plane. -/
abbrev Pt := ℝ × ℝ

/-- Twice the signed area of the triangle with vertices $p,q,r$. -/
def orient (p q r : Pt) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- No three distinct points of $S$ lie on a line. -/
def NoThreeCollinear (S : Finset Pt) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → orient p q r ≠ 0

/-- The line through distinct points $p,q$ of $S$ leaves $(|S|-2)/2$ points in each
open half-plane. -/
def IsHalving (S : Finset Pt) (p q : Pt) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
    2 * (S.filter fun r => 0 < orient p q r).card + 2 = S.card ∧
    2 * (S.filter fun r => orient p q r < 0).card + 2 = S.card

open scoped Classical in
/-- Each halving line is recorded once, as the unordered pair of points on it. -/
noncomputable def halvingLines (S : Finset Pt) : Finset (Finset Pt) :=
  (S.powersetCard 2).filter fun T => ∃ p q, T = {p, q} ∧ IsHalving S p q

/-- The maximum number of halving lines of $n$ points in the plane with no three collinear. -/
noncomputable def h (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset Pt, S.card = n ∧ NoThreeCollinear S ∧ (halvingLines S).card = k}

/-- Two distinct points determine exactly one halving line. -/
@[category test, AMS 5 52]
theorem halvingLines_pair {p q : Pt} (hpq : p ≠ q) :
    halvingLines {p, q} = {{p, q}} := by
  classical
  have hc : ({p, q} : Finset Pt).card = 2 := Finset.card_pair_eq_two_iff.mpr hpq
  have hpair : IsHalving {p, q} p q := by
    simp [IsHalving, hpq, orient, mul_comm]
  rw [halvingLines, ← hc, Finset.powersetCard_self, Finset.filter_eq_self]
  exact fun _ ht => ⟨p, q, Finset.mem_singleton.mp ht, hpair⟩

/-- There are at most $\binom{n}{2}$ halving lines. -/
@[category API, AMS 5 52]
theorem h_le_choose_two (n : ℕ) : h n ≤ n.choose 2 := by
  classical
  apply csSup_le'
  rintro _ ⟨S, rfl, -, rfl⟩
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard 2 S)

def halving_lines.answer : ℕ → ℝ := by sorry

/--
What is the order of growth, up to constant factors, of the maximum number of halving lines
determined by $2m$ points in the plane with no three collinear?
-/
@[category research open, question value, AMS 5 52]
theorem halving_lines :
    (fun m : ℕ ↦ (h (2 * m) : ℝ)) =Θ[atTop] halving_lines.answer := by
  sorry

/--
The maximum number of halving lines satisfies $h(n) = n^{1+o(1)}$ along even $n$
[Gu26, Theorem 1.2]. In particular, $h(2m) = o(m^{1+\varepsilon})$ for every
$\varepsilon > 0$, as conjectured in [ELSS73, Conjecture 5.2].
-/
@[category research solved, AMS 5 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000083&version=1"]
theorem h_exponent :
    Tendsto (fun k : ℕ => Real.log (h (2 * k)) / Real.log (2 * k)) atTop (𝓝 1) := by
  sorry

end Halving
