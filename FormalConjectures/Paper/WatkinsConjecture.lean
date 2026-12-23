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

Let $E/\mathbb{Q}$ be an elliptic curve, given by a global minimal integral Weierstrass model.
By the Mordell–Weil theorem, $E(\mathbb{Q})$ is a finitely generated abelian group of rank
$r = \operatorname{rank} E(\mathbb{Q})$. By the modularity theorem there is a non-constant
morphism $\varphi : X_0(N) \to E$ defined over $\mathbb{Q}$, where $N$ is the conductor of $E$.
The least degree of such a morphism is the modular degree $m_E$.

Watkins conjectured that $2^r$ divides $m_E$, i.e., $r \le v_2(m_E)$. The conjecture is
supported by extensive computation, including curves of rank $4$ and $5$. Kazalicki and Kohen
proved a related statement for odd congruence numbers, and several cases of the conjecture are
known under additional hypotheses. The general divisibility remains open.

The modular degree is given by Zagier's period formula. If $f_E$ is the weight-$2$ newform
attached to $E$, $c_E$ is the Manin constant (characterized independently as the least positive
integer with $c_E \Lambda_{f_E} \subseteq \Lambda_E$), and
$\operatorname{vol}(E) = \frac{1}{2}\Omega_{\mathbb{C}}(E)$ is the covolume of the Néron period
lattice, then
$$m_E \operatorname{vol}(E) = 4\pi^2 c_E^2 \langle f_E, f_E\rangle.$$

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

/-- An integral Weierstrass equation over $\mathbb{Z}$ is a global minimal model when its
discriminant is nonzero and matches the norm of the minimal discriminant ideal over $\mathbb{Q}$. -/
def IsGlobalMinimalModel (E : WeierstrassCurve ℤ) : Prop :=
  E.Δ ≠ 0 ∧ (E.map (Int.castRingHom ℚ)).minimalDiscriminant.absNorm = E.Δ.natAbs

/-- Affine points of the integral model `E` reduced modulo `n`. -/
def setOfPointsModN (E : WeierstrassCurve ℤ) (n : ℕ) :=
  { P : ZMod n × ZMod n |
    let ⟨x, y⟩ := P
    y ^ 2 + (E.a₁ : ZMod n) * x * y + (E.a₃ : ZMod n) * y =
      x ^ 3 + (E.a₂ : ZMod n) * x ^ 2 + (E.a₄ : ZMod n) * x + (E.a₆ : ZMod n) }

instance (E : WeierstrassCurve ℤ) (n : ℕ) [NeZero n] : Fintype (setOfPointsModN E n) := by
  rw [setOfPointsModN]
  infer_instance

/-- The trace of Frobenius $a_p(E) = p - \#E_{\mathrm{aff}}(\mathbb{F}_p)$ for a minimal integral
model `E` at a prime `p` of good reduction. -/
noncomputable def curveAp (E : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] : ℤ :=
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

/-- The eigenform matches the minimal integral elliptic curve at primes of good reduction. -/
def MatchesCurve (E : WeierstrassCurve ℤ) {N : ℕ} (f : CuspForm (Gamma0 N) 2) : Prop :=
  IsNormalisedEigenform f ∧
    ∀ p : ℕ, ∀ hp : p.Prime, (N : ZMod p) ≠ 0 →
      letI : NeZero p := ⟨hp.ne_zero⟩
      cuspCoeff f p = curveAp E p

/-- The conductor of `E`, defined as the least level of a matching weight-$2$ eigenform. -/
noncomputable def conductor (E : WeierstrassCurve ℤ) : ℕ :=
  sInf { N : ℕ | 0 < N ∧ ∃ f : CuspForm (Gamma0 N) 2, MatchesCurve E f }

/-- A fundamental domain for the left action of $\Gamma_0(N)$ on $\mathbb{H}$, obtained by
translating the standard fundamental domain by inverses of left coset representatives
(i.e., right coset representatives $\Gamma_0(N) g$). -/
noncomputable def gamma0FundamentalDomain (N : ℕ) : Set ℍ :=
  ⋃ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
    (((Quotient.out q : SL(2, ℤ))⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) • ModularGroup.fd

/-- The weight-$2$ Petersson norm $\langle f, f\rangle = \int_{\Gamma_0(N)\backslash\mathbb{H}}
|f(z)|^2 y^2 \, \frac{dx\, dy}{y^2}$ against Mathlib's hyperbolic volume measure on $\mathbb{H}$. -/
noncomputable def peterssonNorm {N : ℕ} (f : CuspForm (Gamma0 N) 2) : ℝ :=
  ∫ z in gamma0FundamentalDomain N, ‖f z‖ ^ 2 * (z.im : ℝ) ^ 2 ∂(volume : Measure ℍ)

/-- The regular Néron differential $\omega_E$ evaluated on a tangent vector $(dx, dy)$ at an affine
point $(x, y) \in E(\mathbb{C})$: uses $dx / (2y + a_1 x + a_3)$ where $2y + a_1 x + a_3 \ne 0$,
and the equal regular expression $dy / (3x^2 + 2a_2 x + a_4 - a_1 y)$ at $2$-torsion points where
$2y + a_1 x + a_3 = 0$. -/
noncomputable def neronDifferentialForm (E : WeierstrassCurve ℤ) (x y dx dy : ℂ) : ℂ :=
  let denomX := 2 * y + (E.a₁ : ℂ) * x + (E.a₃ : ℂ)
  if denomX ≠ 0 then
    dx / denomX
  else
    dy / (3 * x ^ 2 + 2 * (E.a₂ : ℂ) * x + (E.a₄ : ℂ) - (E.a₁ : ℂ) * y)

/-- A complex number $\omega \in \mathbb{C}$ lies in the Néron period lattice $\Lambda_E$ if it is
the integral of the regular Néron differential $\omega_E$ along a $C^1$ closed loop on the affine
locus of $E(\mathbb{C})$. -/
def IsNeronPeriod (E : WeierstrassCurve ℤ) (ω : ℂ) : Prop :=
  ∃ (γ : ℝ → ℂ × ℂ), ContDiff ℝ 1 γ ∧ γ 0 = γ 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      let x := (γ t).1
      let y := (γ t).2
      y ^ 2 + (E.a₁ : ℂ) * x * y + (E.a₃ : ℂ) * y =
        x ^ 3 + (E.a₂ : ℂ) * x ^ 2 + (E.a₄ : ℂ) * x + (E.a₆ : ℂ)) ∧
    ω = ∫ t in (0 : ℝ)..1,
      neronDifferentialForm E (γ t).1 (γ t).2
        (deriv (fun s => (γ s).1) t) (deriv (fun s => (γ s).2) t)

/-- Convex combination of two points in the upper half-plane, clamped to $t \in [0, 1]$. -/
noncomputable def upperHalfPlaneSegment (z₀ z₁ : ℍ) (t : ℝ) : ℍ :=
  let s : ℝ := max 0 (min 1 t)
  ⟨((1 - s : ℝ) : ℂ) * (z₀ : ℂ) + (s : ℂ) * (z₁ : ℂ), by
    have hs0 : 0 ≤ s := le_max_left 0 _
    have hs1 : s ≤ 1 := max_le (by norm_num) (min_le_left 1 t)
    have hz0 : 0 < (z₀ : ℂ).im := z₀.2
    have hz1 : 0 < (z₁ : ℂ).im := z₁.2
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    by_cases h : s = 0
    · simp [h]; exact z₀.2
    · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h)
      nlinarith⟩

/-- The period of a weight-$2$ cusp form $f \in S_2(\Gamma_0(N))$ along a matrix
$\gamma \in \Gamma_0(N)$, given by the straight-line holomorphic path integral
$\int_{i}^{\gamma \cdot i} 2\pi i\, f(z)\, dz$ in the upper half-plane $\mathbb{H}$. -/
noncomputable def cuspFormPeriod {N : ℕ} (f : CuspForm (Gamma0 N) 2) (γ : Gamma0 N) : ℂ :=
  let z₀ : ℍ := ⟨Complex.I, by simp⟩
  let z₁ : ℍ := ((γ.1 : SL(2, ℤ)) : GL (Fin 2) ℝ) • z₀
  ∫ t in (0 : ℝ)..1,
    (2 * Real.pi * Complex.I) * f (upperHalfPlaneSegment z₀ z₁ t) * ((z₁ : ℂ) - (z₀ : ℂ))

/-- The covolume $\operatorname{vol}(E) = \frac{1}{2}\Omega_{\mathbb{C}}(E)$ of the Néron period
lattice of a minimal integral model `E`, using `WeierstrassCurve.complexPeriod`. -/
noncomputable def periodVolume (E : WeierstrassCurve ℤ) : ℝ :=
  (1 / 2 : ℝ) * (E.map (Int.castRingHom ℂ)).complexPeriod

/-- The Manin constant $c_E$ of a minimal integral model `E`: the least positive integer `c` such
that $c \Lambda_{f_E} \subseteq \Lambda_E$, where $\Lambda_{f_E}$ is the period lattice of the
associated weight-$2$ newform $f_E$ and $\Lambda_E$ is the Néron period lattice of `E`. -/
noncomputable def maninConstant (E : WeierstrassCurve ℤ) : ℕ :=
  sInf { c : ℕ | 0 < c ∧
    ∃ f : CuspForm (Gamma0 (conductor E)) 2, MatchesCurve E f ∧
      ∀ γ : Gamma0 (conductor E), IsNeronPeriod E ((c : ℂ) * cuspFormPeriod f γ) }

/-- The modular degree $m_E$ of a minimal integral model `E`, defined by Zagier's period formula
$m_E \operatorname{vol}(E) = 4\pi^2 c_E^2 \langle f_E, f_E\rangle$. -/
noncomputable def modularDegree (E : WeierstrassCurve ℤ) : ℕ :=
  sInf { d : ℕ | 0 < d ∧
    ∃ f : CuspForm (Gamma0 (conductor E)) 2, MatchesCurve E f ∧
      (d : ℝ) * periodVolume E =
        4 * Real.pi ^ 2 * (maninConstant E : ℝ) ^ 2 * peterssonNorm f }

/-- The Mordell–Weil rank of $E(\mathbb{Q})$. -/
noncomputable def mordellWeilRank (E : WeierstrassCurve ℤ) : ℕ :=
  Module.finrank ℤ (E.map (Int.castRingHom ℚ)).toAffine.Point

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

/-- The minimal integral model of `11a3` ($y^2 + y = x^3 - x^2$, discriminant $-11$). -/
def curve11a3 : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := -1, a₃ := 1, a₄ := 0, a₆ := 0 }

/-- The discriminant of `11a3` is $-11$, hence nonzero. -/
@[category test, AMS 11]
theorem curve11a3_delta : curve11a3.Δ = -11 := by
  norm_num [curve11a3, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- $0$ lies in the Néron period lattice of `11a3` (via the constant loop at $(0, 0)$). -/
@[category test, AMS 11]
theorem curve11a3_zero_isNeronPeriod : IsNeronPeriod curve11a3 0 := by
  refine ⟨fun _ => (0, 0), contDiff_const, rfl, ?_, ?_⟩
  · intro _ _
    simp [curve11a3]
  · simp [neronDifferentialForm]

/-- At $p = 2$, the curve `11a3` ($y^2 + y = x^3 - x^2$) has $4$ affine $\mathbb{F}_2$-points,
giving $a_2(11a3) = 2 - 4 = -2$. -/
@[category test, AMS 11]
theorem curve11a3_a2 : curveAp curve11a3 2 = -2 := by
  have hcard : Fintype.card (setOfPointsModN curve11a3 2) = 4 := by
    have hmem : ∀ P : ZMod 2 × ZMod 2, P ∈ setOfPointsModN curve11a3 2 := by
      rintro ⟨x, y⟩
      simp only [setOfPointsModN, curve11a3, Set.mem_ofPred_eq]
      fin_cases x <;> fin_cases y <;> decide
    have e : setOfPointsModN curve11a3 2 ≃ ZMod 2 × ZMod 2 :=
      { toFun := Subtype.val, invFun := fun P => ⟨P, hmem P⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]
    decide
  simp [curveAp, hcard]

/-- **Watkins's conjecture** (2002). For every elliptic curve $E/\mathbb{Q}$ given by a global
minimal integral Weierstrass model of Mordell–Weil rank $r$, the modular degree $m_E$ is divisible
by $2^r$. -/
@[category research open, AMS 11]
theorem watkins_conjecture (E : WeierstrassCurve ℤ) (hmin : IsGlobalMinimalModel E) :
    2 ^ mordellWeilRank E ∣ modularDegree E := by
  sorry

end WatkinsConjecture
