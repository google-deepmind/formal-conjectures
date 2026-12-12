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
- [Gol1982] Dorian Goldfeld. "Sur les produits partiels eulériens attachés aux courbes elliptiques."
  C. R. Acad. Sci. Paris Sér. I Math. 294 (1982), no. 14, 471-474,
  [zbMATH](https://zbmath.org/0494.14007)
- [Con2005] Keith Conrad. "Partial Euler products on the critical line." Canad. J. Math. 57 (2005),
  no. 2, 267-297, Theorem 1.1,
  [doi](https://doi.org/10.4153/CJM-2005-012-6)
- [She2023] Arshay Sheth. "Euler product asymptotics for $L$-functions of elliptic curves",
  Conjecture 1.1 and Theorem 1.3, [arXiv:2312.05236](https://arxiv.org/abs/2312.05236)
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

end NumberField

namespace Rat

variable (E : Affine ℚ) [E.IsElliptic]

/-- The **weak Birch and Swinnerton-Dyer conjecture** over `ℚ`, a Clay Millennium Prize Problem. -/
@[category research open, AMS 11 14]
theorem weakBSD : NumberField.WeakBSD E := by
  sorry

/-- The **strong Birch and Swinnerton-Dyer conjecture** over `ℚ`. -/
@[category research open, AMS 11 14]
theorem strongBSD : NumberField.StrongBSD E := by
  sorry

end Rat

namespace Rat

open Filter Topology IsDedekindDomain NumberField Real

/-- The local factor `N_p / p` of an elliptic curve `E` over `ℚ` at a prime `p`, where `N_p` is the
number of nonsingular points of the reduction of a minimal Weierstrass model of `E` at `p`.
Concretely, it is the local polynomial `1 - a_p T + p T ^ 2` (good reduction), `1 - T` or `1 + T`
(split or nonsplit multiplicative reduction) or `1` (additive reduction) of Mathlib's
`WeierstrassCurve.localPolynomial` at `p`, evaluated at `T = 1 / p`. -/
noncomputable def localFactor (E : Affine ℚ) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
    Polynomial.aeval (1 / (p : ℝ))
      ((E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ))
  else 1

/-- The partial Euler product `∏_{p ≤ x} N_p / p` of an elliptic curve `E` over `ℚ`, over the primes
`p ≤ x`. See `localFactor`. -/
noncomputable def partialEulerProduct (E : Affine ℚ) (x : ℝ) : ℝ :=
  ∏ p ∈ (⌊x⌋₊ + 1).primesBelow, localFactor E p

/-- The partial Euler product is empty, so equal to `1`, below `2`. -/
@[category API, AMS 11 14]
theorem partialEulerProduct_of_lt_two (E : Affine ℚ) {x : ℝ} (hx : x < 2) :
    partialEulerProduct E x = 1 := by
  have h : ⌊x⌋₊ + 1 ≤ 2 := by
    have : ⌊x⌋₊ ≤ 1 := Nat.lt_succ_iff.1 ((Nat.floor_lt' (by norm_num)).2 (by simpa using hx))
    omega
  have : (⌊x⌋₊ + 1).primesBelow = ∅ := by
    ext p
    simp only [Nat.mem_primesBelow, Finset.notMem_empty, iff_false, not_and]
    intro hp hpp
    have := hpp.two_le
    omega
  simp [partialEulerProduct, this]

/-- The **original Birch and Swinnerton-Dyer conjecture** ([BSD1965], in the form stated in
[She2023, Conjecture 1.1]; see also [Con2005, §1]): for an elliptic curve `E` over `ℚ`, the
partial Euler products `∏_{p ≤ x} N_p / p` grow like `C (log x) ^ r`, where `r = rk E(ℚ)` and
`C > 0` is a constant depending on `E`, that is,
$$\prod_{p \le x} \frac{N_p}{p} \sim C (\log x)^{\operatorname{rk} E(\mathbb{Q})}
  \quad (x \to \infty).$$
Here `N_p` counts the nonsingular points of the reduction of a minimal model at `p`
(see `localFactor`). The choice of factors at the finitely many bad primes only changes `C`.
This is the form of the conjecture that [Gol1982] used (see
`bsd_euler_product_asymptotic.variants.goldfeld`). -/
@[category research open, AMS 11 14]
theorem bsd_euler_product_asymptotic (E : Affine ℚ) [E.IsElliptic] :
    ∃ C : ℝ, 0 < C ∧ Tendsto
      (fun x : ℝ => partialEulerProduct E x / (C * log x ^ Module.finrank ℤ E.Point))
      atTop (𝓝 1) := by
  sorry

/-- **Goldfeld's theorem** ([Gol1982]; in the form of [Con2005], Theorem 1.1). Let `E` be an
elliptic curve over `ℚ` and suppose that `∏_{p ≤ x} N_p / p ∼ C (log x) ^ r` as `x → ∞`, with
`C > 0` and `r ∈ ℝ`. Then the (analytically continued) `L`-series `L(E, s)` has no zeros for
$\operatorname{Re} s > 1$, that is, it satisfies the Riemann hypothesis, `r` is the order of vanishing
of `L(E, s)` at `s = 1`, and
$$C = \frac{r!}{L^{(r)}(E, 1)} \sqrt{2} e^{r \gamma},$$
where `γ` is Euler's constant. The leading Taylor coefficient `L⁽ʳ⁾(E, 1) / r!` is
`meromorphicTrailingCoeffAt L 1`. The continuation exists by the modularity theorem
(`HasseWeil.exists_hasAnalyticContinuation_rat`). The theorem does not identify `r` with the rank
of `E(ℚ)`. -/
@[category research solved, AMS 11 14]
theorem bsd_euler_product_asymptotic.variants.goldfeld (E : Affine ℚ) [E.IsElliptic]
    (C r : ℝ) (hC : 0 < C)
    (h : Tendsto (fun x : ℝ => partialEulerProduct E x / (C * log x ^ r)) atTop (𝓝 1))
    (L : ℂ → ℂ) (hL : HasseWeil.HasAnalyticContinuation E L) :
    (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧ ∃ n : ℕ, r = n ∧ meromorphicOrderAt L 1 = n ∧
      (C : ℂ) = (√2 * exp (n * eulerMascheroniConstant) : ℝ) / meromorphicTrailingCoeffAt L 1 := by
  sorry

end Rat

end WeierstrassCurve.Affine
