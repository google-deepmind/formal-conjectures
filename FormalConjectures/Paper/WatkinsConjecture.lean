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
# Watkins's Conjecture on the Modular Degree

Let $E/\mathbb{Q}$ be an elliptic curve. By the Mordell–Weil theorem, $E(\mathbb{Q})$ is a finitely
generated abelian group. Its rank is $r = \operatorname{rank} E(\mathbb{Q})$. By the modularity
theorem there is a non-constant morphism $\varphi : X_0(N) \to E$ defined over $\mathbb{Q}$, where
$N$ is the conductor of $E$. The least degree of such a morphism is the modular degree $m_E$.

Watkins conjectured that $2^r$ divides $m_E$. Equivalently, $r \le v_2(m_E)$. The conjecture is
supported by extensive computation, including curves of rank $4$ and $5$. Kazalicki and Kohen
proved a related statement for odd congruence numbers, and several cases of the conjecture are
known under additional hypotheses. The general divisibility remains open.

The modular degree is defined by Zagier's period formula. If $f_E$ is the weight-$2$ newform
attached to $E$, $c_E$ is the Manin constant, and $\operatorname{vol}(E)$ is the area of a
fundamental parallelogram for the Néron period lattice, then
$$4\pi^2 \langle f_E, f_E\rangle = m_E\, c_E^2\, \operatorname{vol}(E).$$
The conductor is the least level at which a normalized weight-$2$ eigenform matches the local
data of $E$.

*References:*
- M. Watkins, *Computing the modular degree of an elliptic curve*, Experiment. Math.
  **11** (2002), 487–502, Conjecture 4.1.
- D. Zagier, *Modular parametrizations of elliptic curves*, Canad. Math. Bull. **28** (1985),
  372–384.
- M. Kazalicki and D. Kohen, *On a special case of Watkins' conjecture*, Proc. Amer. Math. Soc.
  **146** (2018), 541–545; corrigendum, Proc. Amer. Math. Soc. **147** (2019).
- N. Dummigan, *On a conjecture of Watkins*, J. Théor. Nombres Bordeaux **18** (2006), 345–355.
-/

@[expose] public section

open Complex CongruenceSubgroup MeasureTheory ModularFormClass UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

namespace WatkinsConjecture

/-- Reduction of a rational modulo `n`, used only to count points over `ZMod n`. -/
def ratRed (q : ℚ) (n : ℕ) : ZMod n :=
  (q.num : ZMod n) * (q.den : ZMod n)⁻¹

/-- Affine points of `E` over `ZMod n`. -/
def setOfPointsModN (E : WeierstrassCurve ℚ) (n : ℕ) :=
  { P : ZMod n × ZMod n |
    let ⟨x, y⟩ := P
    y ^ 2 + ratRed E.a₁ n * x * y + ratRed E.a₃ n * y =
      x ^ 3 + ratRed E.a₂ n * x ^ 2 + ratRed E.a₄ n * x + ratRed E.a₆ n }

instance (E : WeierstrassCurve ℚ) (n : ℕ) [NeZero n] : Fintype (setOfPointsModN E n) := by
  rw [setOfPointsModN]
  infer_instance

/-- The trace of Frobenius $a_p(E) = p - \#E(\mathbb{F}_p)$, using affine points. -/
noncomputable def curveAp (E : WeierstrassCurve ℚ) (p : ℕ) [NeZero p] : ℤ :=
  (p : ℤ) - (Fintype.card (setOfPointsModN E p) : ℤ)

/-- The `n`-th Fourier coefficient of a cusp form of level `N`. -/
noncomputable def cuspCoeff {N : ℕ} (f : CuspForm (Gamma0 N) 2) (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 f).coeff n

/-- A normalized weight-$2$ eigenform, in the sense used for the modularity theorem. -/
def IsNormalisedEigenform {N : ℕ} (f : CuspForm (Gamma0 N) 2) : Prop :=
  cuspCoeff f 1 = 1 ∧
    (∀ m n : ℕ, m.Coprime n → cuspCoeff f (m * n) = cuspCoeff f m * cuspCoeff f n) ∧
    ∀ p r : ℕ, p.Prime → 2 ≤ r →
      cuspCoeff f (p ^ r) =
        if (N : ZMod p) ≠ 0 then
          cuspCoeff f p * cuspCoeff f (p ^ (r - 1)) -
            p * cuspCoeff f (p ^ (r - 2))
        else cuspCoeff f p ^ r

/-- The eigenform matches the elliptic curve at primes of good reduction for the level. -/
def MatchesCurve (E : WeierstrassCurve ℚ) {N : ℕ} (f : CuspForm (Gamma0 N) 2) : Prop :=
  IsNormalisedEigenform f ∧
    ∀ p : ℕ, ∀ hp : p.Prime, (N : ZMod p) ≠ 0 →
      letI : NeZero p := ⟨hp.ne_zero⟩
      cuspCoeff f p = curveAp E p

/-- The conductor of `E`, defined as the least level of a matching weight-$2$ eigenform. -/
noncomputable def conductor (E : WeierstrassCurve ℚ) : ℕ :=
  sInf { N : ℕ | 0 < N ∧ ∃ f : CuspForm (Gamma0 N) 2, MatchesCurve E f }

/-- A fundamental domain for $\Gamma_0(N)$, as a union of translates of the standard domain. -/
noncomputable def gamma0FundamentalDomain (N : ℕ) : Set ℍ :=
  ⋃ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
    ((Quotient.out q : SL(2, ℤ)) : GL (Fin 2) ℝ) • ModularGroup.fd

/-- The Petersson norm $\langle f, f\rangle = \int |f(z)|^2 \, dx\, dy$ for weight $2$. -/
noncomputable def peterssonNorm {N : ℕ} (f : CuspForm (Gamma0 N) 2) : ℝ :=
  ∫ z in gamma0FundamentalDomain N, ‖f z‖ ^ 2 ∂(volume : Measure ℍ)

/-- The invariant differential $dx / (2y + a_1 x + a_3)$ on the affine model. -/
noncomputable def invariantDifferential (E : WeierstrassCurve ℚ) (x y : ℂ) : ℂ :=
  1 / (2 * y + E.a₁ * x + E.a₃)

/-- The Néron period lattice of `E(ℂ)`, generated by integrals of the invariant differential
along closed paths. A period is recorded by its value in `ℂ`. -/
def IsPeriod (E : WeierstrassCurve ℚ) (ω : ℂ) : Prop :=
  ∃ (γ : ℝ → ℂ × ℂ), Continuous γ ∧ γ 0 = γ 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      let x := (γ t).1
      let y := (γ t).2
      y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) ∧
    ω = ∫ t in (0 : ℝ)..1, invariantDifferential E (γ t).1 (γ t).2 * deriv (fun s => (γ s).1) t

/-- The covolume of the Néron period lattice: the area of a fundamental parallelogram. -/
noncomputable def periodVolume (E : WeierstrassCurve ℚ) : ℝ :=
  sInf { v : ℝ | ∃ ω₁ ω₂ : ℂ, IsPeriod E ω₁ ∧ IsPeriod E ω₂ ∧
    LinearIndependent ℝ ![ω₁, ω₂] ∧ v = |ω₁.re * ω₂.im - ω₁.im * ω₂.re| }

/-- The Manin constant of `E`: the positive integer `c` such that the pullback of the Néron
differential under the modular parametrization is `2π i c f_E(z) dz`. It is characterized as the
least positive integer for which the period formula produces an integer degree. -/
noncomputable def maninConstant (E : WeierstrassCurve ℚ) : ℕ :=
  sInf { c : ℕ | 0 < c ∧
    ∃ f : CuspForm (Gamma0 (conductor E)) 2, MatchesCurve E f ∧
      ∃ d : ℕ, 0 < d ∧
        (d : ℝ) * (c : ℝ) ^ 2 * periodVolume E = 4 * Real.pi ^ 2 * peterssonNorm f }

/-- The modular degree of `E`, defined by Zagier's period formula
$4\pi^2\langle f_E,f_E\rangle = m_E c_E^2 \operatorname{vol}(E)$. -/
noncomputable def modularDegree (E : WeierstrassCurve ℚ) : ℕ :=
  sInf { d : ℕ | 0 < d ∧
    ∃ f : CuspForm (Gamma0 (conductor E)) 2, MatchesCurve E f ∧
      (d : ℝ) * (maninConstant E : ℝ) ^ 2 * periodVolume E =
        4 * Real.pi ^ 2 * peterssonNorm f }

/-- The Mordell–Weil rank of `E(\mathbb{Q})`. -/
noncomputable def mordellWeilRank (E : WeierstrassCurve ℚ) [DecidableEq ℚ] : ℕ :=
  Module.finrank ℤ E.toAffine.Point

/-- Rank zero contributes the trivial divisibility $2^0 \mid m$. -/
@[category test, AMS 11]
theorem two_pow_rank_zero_dvd (m : ℕ) : 2 ^ 0 ∣ m := by
  simp

/-- For nonzero `m`, divisibility by $2^r$ is equivalent to $r \le v_2(m)$. -/
@[category test, AMS 11]
theorem two_pow_dvd_iff_le_factorization {r m : ℕ} (hm : m ≠ 0) :
    2 ^ r ∣ m ↔ r ≤ m.factorization 2 :=
  Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm

/-- If `m` is odd and $2^r$ divides `m`, then `r = 0`. -/
@[category test, AMS 11]
theorem rank_eq_zero_of_odd_modular_degree {r m : ℕ} (hm : m ≠ 0) (hodd : ¬ 2 ∣ m)
    (hdvd : 2 ^ r ∣ m) : r = 0 := by
  have hle : r ≤ m.factorization 2 :=
    (two_pow_dvd_iff_le_factorization hm).mp hdvd
  have hzero : m.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hodd
  omega

/-- The curve `11a1`: $y^2 + y = x^3 - x^2$. -/
def curve11a1 : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := -1, a₃ := 1, a₄ := 0, a₆ := 0 }

/-- The discriminant of `11a1` is nonzero, so the curve is elliptic. -/
@[category test, AMS 11]
theorem curve11a1_delta_ne_zero : curve11a1.Δ ≠ 0 := by
  norm_num [curve11a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- `11a1` is an elliptic curve over $\mathbb{Q}$. -/
@[category test, AMS 11]
instance curve11a1_isElliptic : curve11a1.IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr curve11a1_delta_ne_zero

/-- **Watkins's conjecture** (2002). For every elliptic curve $E/\mathbb{Q}$ of Mordell–Weil
rank $r$, the modular degree $m_E$ is divisible by $2^r$. -/
@[category research open, AMS 11]
theorem watkins_conjecture (E : WeierstrassCurve ℚ) [E.IsElliptic] [DecidableEq ℚ] :
    2 ^ mordellWeilRank E ∣ modularDegree E := by
  sorry

end WatkinsConjecture
