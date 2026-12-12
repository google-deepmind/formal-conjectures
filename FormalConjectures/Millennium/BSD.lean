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
public import FormalConjectures.Wikipedia.EllipticCurveRank
public import FormalConjectures.Wikipedia.HasseWeil


/-!
# The Birch and Swinnerton-Dyer (BSD) Conjecture

## References

- [The Clay Institute](https://www.claymath.org/millennium/birch-and-swinnerton-dyer-conjecture/),
  official problem description by Andrew Wiles:
  [claymath.org](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf)
- [BSD1965] B. J. Birch and H. P. F. Swinnerton-Dyer. "Notes on elliptic curves. II."
  Journal fur die reine und angewandte Mathematik 218 (1965), 79-108,
  [doi](https://doi.org/10.1515/crll.1965.218.79)
- [Tate1966] John Tate. "On the conjectures of Birch and Swinnerton-Dyer and a geometric analog."
  Seminaire Bourbaki, Vol. 9, Exp. No. 306 (1966), 415-440,
  [numdam](https://www.numdam.org/item/SB_1964-1966__9__415_0/)
- [Gross2011] Benedict H. Gross. "Lectures on the conjecture of Birch and Swinnerton-Dyer."
  Arithmetic of L-functions, IAS/Park City Math. Ser. 18, AMS (2011), 169-209,
  [math.harvard.edu](https://people.math.harvard.edu/~gross/preprints/lectures-pcmi.pdf)
- [Ang2025] David Kurniadi Angdinata. "L-functions of Dirichlet twists of elliptic curves:
  computations and congruences." PhD thesis, University College London (2025),
  [discovery.ucl.ac.uk](https://discovery.ucl.ac.uk/10223687/1/main-pages.pdf)
- [Ada] Tom Adamczewski. "Autoformalized conjectures",
  [Birch and Swinnerton-Dyer](https://tadamcz.com/autoformalization-results/#/p/wp-birch-and-swinnerton-dyer-conjecture)
- [DD2010] Tim Dokchitser and Vladimir Dokchitser. "On the Birch-Swinnerton-Dyer quotients
  modulo squares." Annals of Mathematics 172 (2010), 567-596, Conjecture 2.1,
  [annals](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n1-p11-p.pdf)
-/

@[expose] public section

namespace WeierstrassCurve.Affine

open Projective HasseWeil NumberField

attribute [local instance] EllipticCurveRank.mordell_weil

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : Affine K)

/-- The **weak Birch and Swinnerton-Dyer conjecture** for a number field `K`: for every elliptic
curve `E` over `K`, the L-series of `E` has a meromorphic continuation whose order at `s = 1` is
`rk E(K)`. Following [DD2010], Conjecture 2.1 (1), the continuation is asserted rather than assumed,
so this implies `HasseWeil.exists_hasMeromorphicContinuation`. [Tate1966], Conjecture (A) and
[Gross2011], Conjecture 2.10 instead take a continuation as given and state only the order, and
[Gross2011] needs one only near `s = 1`. By `HasseWeil.HasMeromorphicContinuation.unique` the order
does not depend on which continuation is taken, so the two readings differ exactly by the
Hasse--Weil conjecture. -/
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

/-- The *BSD quotient* of [DD2010], the leading coefficient predicted by BSD over a number field,
using the non-normalised regulator and dividing by the square root of the absolute field
discriminant. -/
noncomputable def bsdQuotient [E.IsElliptic] : ℝ :=
  E.period * Point.regulator E * Nat.card E.tateShafarevich * E.toProjective.tamagawaProduct /
      (|(discr K : ℝ)|.sqrt * (Nat.card <| AddCommGroup.torsion E.Point) ^ 2 : ℝ)

/-- The **strong Birch and Swinnerton-Dyer conjecture** over a number field `K`: for every elliptic
curve `E` over `K`, a meromorphic continuation of its L-series has order `rk E(K)` at `s = 1`, the
Tate--Shafarevich group is finite, and the leading coefficient of its L-series is
`L⁽ʳ⁾(E, 1) / r! = Ω(E)·Reg(E)·|Sha(E)|·∏ᵥcᵥ / √|Δ(K)|·|E(K)ₜₒᵣₛ|²`. See [DD2010], Conjecture 2.1. -/
def StrongBSD [E.IsElliptic] : Prop := ∃ L : ℂ → ℂ,
  HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
    Finite E.tateShafarevich ∧ meromorphicTrailingCoeffAt L 1 = bsdQuotient E

/-- The **weak Birch and Swinnerton-Dyer conjecture** ([DD2010], Conjecture 2.1 (1); the order
statement on its own is [Tate1966], Conjecture (A)). -/
@[category research open, AMS 11 14]
theorem weakBSD [E.IsElliptic] : WeakBSD E := by
  sorry

/-- The **strong Birch and Swinnerton-Dyer conjecture** ([DD2010], Conjecture 2.1). -/
@[category research open, AMS 11 14]
theorem strongBSD [E.IsElliptic] : StrongBSD E := by
  sorry

/-- Strong BSD implies weak BSD, since the meromorphic continuation witnessing the strong conjecture
already has the predicted order at `s = 1`. -/
@[category API, AMS 11 14]
theorem StrongBSD.weakBSD [E.IsElliptic] (h : StrongBSD E) : WeakBSD E :=
  ⟨h.choose, h.choose_spec.left, h.choose_spec.right.left⟩

/-- For an analytic continuation of the Hasse--Weil L-series, weak BSD says that the
order of the Taylor series at the central point is the Mordell--Weil rank. -/
@[category API, AMS 11 14]
theorem weakBSD_iff_analyticOrder {L : ℂ → ℂ} (hL : HasAnalyticContinuation E L) :
    WeakBSD E ↔ analyticOrderAt L 1 = Module.finrank ℤ E.Point := by
  constructor
  · rintro ⟨F, hF, hord⟩
    apply ENat.map_natCast_injective (α := ℤ)
    exact (hL.1 1).meromorphicOrderAt_eq.symm.trans
      ((meromorphicOrderAt_congr (hL.hasMeromorphicContinuation.unique hF 1)).trans hord)
  · intro hord
    exact ⟨L, hL.hasMeromorphicContinuation,
      (hL.1 1).meromorphicOrderAt_eq.trans (congrArg (ENat.map (Nat.cast : ℕ → ℤ)) hord)⟩

/-- Weak BSD is equivalent to the vanishing of every derivative below the Mordell--Weil rank
at $s = 1$ and the nonvanishing of the derivative at that rank. -/
@[category API, AMS 11 14]
theorem weakBSD_iff_iteratedDeriv {L : ℂ → ℂ} (hL : HasAnalyticContinuation E L) :
    WeakBSD E ↔ (∀ k < Module.finrank ℤ E.Point, iteratedDeriv k L 1 = 0) ∧
      iteratedDeriv (Module.finrank ℤ E.Point) L 1 ≠ 0 :=
  (weakBSD_iff_analyticOrder E hL).trans
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hL.1 1))

end NumberField

namespace Rat

variable (E : Affine ℚ) [E.IsElliptic]

/-- The **weak Birch and Swinnerton-Dyer conjecture** over $\mathbb{Q}$, a Clay Millennium Prize
Problem. For an entire continuation of `E.LSeries`, `NumberField.weakBSD_iff_iteratedDeriv`
expresses the predicted first nonzero Taylor coefficient at $s = 1$.

Wiles (p. 2) omits the Euler factors at primes dividing $2\Delta$ in his chosen integral equation.
These may include primes of good reduction. The omitted factors are holomorphic and nonzero at
$s = 1$, so they preserve the order. The formal equivalence uses Mathlib's `E.LSeries` throughout. -/
@[category research open, AMS 11 14]
theorem weakBSD : NumberField.WeakBSD E := by
  sorry

/-- The **strong Birch and Swinnerton-Dyer conjecture** over `ℚ`. -/
@[category research open, AMS 11 14]
theorem strongBSD : NumberField.StrongBSD E := by
  sorry

end Rat

end WeierstrassCurve.Affine
