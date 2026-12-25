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
# The Kawaguchi–Silverman conjecture for dominant rational self-maps of $\mathbb{P}^N$

Let $f : \mathbb{P}^N \dashrightarrow \mathbb{P}^N$ ($N \ge 2$) be a dominant rational self-map
defined over $\mathbb{Q}$, represented by a coprime tuple of homogeneous polynomials
$F = (F_0, \dots, F_N) \in \mathbb{Q}[x_0, \dots, x_N]^{N+1}$ of common degree $d \ge 1$.
The first dynamical degree is
$$\lambda_1(f) = \lim_{n \to \infty} \deg(f^n)^{1/n},$$
where $\deg(f^n)$ is the degree of the reduced homogeneous representation of the $n$-th iterate
$f^n$. For a rational point $P \in \mathbb{P}^N(\mathbb{Q})$ whose forward orbit avoids the
indeterminacy locus, the arithmetic degree is
$$\alpha_f(P) = \lim_{n \to \infty} h^+(f^n(P))^{1/n},$$
where $h$ is the standard logarithmic Weil height on $\mathbb{P}^N(\mathbb{Q})$ and
$h^+ = \max(1, h)$.

The Kawaguchi–Silverman conjecture ([KS16, Conjecture 6(d)]; [Mat26, Conjecture 2.10]) asserts
that if the forward orbit of $P$ is Zariski dense in $\mathbb{P}^N$, then the arithmetic degree
$\alpha_f(P)$ exists and equals $\lambda_1(f)$.

*References:*
- [KS16] S. Kawaguchi and J. H. Silverman, *On the dynamical and arithmetic degrees of rational
  self-maps of algebraic varieties*, J. Reine Angew. Math. **713** (2016), 21–48, Conjecture 6(d).
- [Mat26] Y. Matsuzawa, *Recent advances on the Kawaguchi–Silverman conjecture*, Simons Symposia,
  Springer, 2026, Definitions 2.3, 2.5 and Conjecture 2.10.
-/

@[expose] public section

open Filter Topology

namespace KawaguchiSilvermanConjecture

/-- The truncated height $h^+ = \max(1, h)$. -/
noncomputable def hPlus (h : ℝ) : ℝ :=
  max 1 h

/-- The arithmetic degree of an orbit sequence `orbit` is `α` when
$h^+(\mathrm{orbit}(n))^{1/n} \to \alpha$. -/
def HasArithmeticDegree {X : Type} (h : X → ℝ) (orbit : ℕ → X) (α : ℝ) : Prop :=
  Tendsto (fun n : ℕ => hPlus (h (orbit n)) ^ ((1 : ℝ) / n)) atTop (𝓝 α)

/-- The first dynamical degree is `δ` when $\deg(f^n)^{1/n} \to \delta$. -/
def HasDynamicalDegree (degSeq : ℕ → ℝ) (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => degSeq n ^ ((1 : ℝ) / n)) atTop (𝓝 δ)

/-- A nonzero vector $z \in \mathbb{Z}^{N+1}$ is primitive when the gcd of its entries is $1$. -/
def IsPrimitiveIntVec {N : ℕ} (z : Fin (N + 1) → ℤ) : Prop :=
  z ≠ 0 ∧ (Finset.univ.gcd fun i => (z i).natAbs) = 1

/-- Standard logarithmic Weil height on nonzero rational homogeneous coordinates
$v \in \mathbb{Q}^{N+1} \setminus \{0\}$: the logarithm of the $\ell^\infty$-norm of a primitive
integer scalar multiple of $v$. -/
noncomputable def projWeilHeight {N : ℕ} (v : Fin (N + 1) → ℚ) : ℝ :=
  sInf {r : ℝ | ∃ (c : ℚ) (z : Fin (N + 1) → ℤ),
    c ≠ 0 ∧ IsPrimitiveIntVec z ∧ (∀ i, (z i : ℚ) = c * v i) ∧
    r = Real.log (Finset.univ.sup' Finset.univ_nonempty fun i => ((z i).natAbs : ℝ))}

/-- A tuple of homogeneous polynomials in $\mathbb{Q}[x_0, \dots, x_N]$ of common degree `d` is
reduced (coprime) when its entries share no nonconstant common factor. -/
def IsReducedHomogeneousTuple {N : ℕ} (d : ℕ)
    (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ) : Prop :=
  (∀ i, (F i).IsHomogeneous d) ∧
  (∃ i, F i ≠ 0) ∧
  (∀ g : MvPolynomial (Fin (N + 1)) ℚ, (∀ i, g ∣ F i) → IsUnit g)

/-- A rational self-map of $\mathbb{P}^N$ over $\mathbb{Q}$ is dominant when no nonzero homogeneous
polynomial pulls back to zero. -/
def IsDominantRationalMap {N : ℕ} (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ) : Prop :=
  ∀ (m : ℕ) (g : MvPolynomial (Fin (N + 1)) ℚ),
    g.IsHomogeneous m → g ≠ 0 → MvPolynomial.bind₁ F g ≠ 0

/-- Raw polynomial composition iterates of a tuple $F = (F_0, \dots, F_N)$. -/
noncomputable def rawIterate {N : ℕ} (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ) :
    ℕ → (Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ)
  | 0 => fun i => MvPolynomial.X i
  | n + 1 => fun i => MvPolynomial.bind₁ (rawIterate F n) (F i)

/-- The reduced degree $\deg(f^n)$ of the $n$-th iterate of $F$: the degree of the reduced
homogeneous tuple obtained after cancelling any common homogeneous factor from `rawIterate F n`. -/
noncomputable def iterateDegree {N : ℕ} (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ) (n : ℕ) :
    ℕ :=
  sInf {m : ℕ | ∃ (G : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ)
    (h : MvPolynomial (Fin (N + 1)) ℚ),
    h ≠ 0 ∧ IsReducedHomogeneousTuple m G ∧ ∀ i, rawIterate F n i = h * G i}

/-- Coordinatewise forward orbit of a rational homogeneous vector $P \in \mathbb{Q}^{N+1}$ under
$F$. -/
noncomputable def rawOrbit {N : ℕ} (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ)
    (P : Fin (N + 1) → ℚ) : ℕ → (Fin (N + 1) → ℚ)
  | 0 => P
  | n + 1 => fun i => MvPolynomial.eval (rawOrbit F P n) (F i)

/-- A sequence of projective points in $\mathbb{P}^N(\mathbb{Q})$ is Zariski dense when no nonzero
homogeneous polynomial over $\mathbb{Q}$ vanishes on all of them. -/
def IsZariskiDenseOrbit {N : ℕ} (orbit : ℕ → (Fin (N + 1) → ℚ)) : Prop :=
  ∀ (m : ℕ) (g : MvPolynomial (Fin (N + 1)) ℚ),
    g.IsHomogeneous m → (∀ n, MvPolynomial.eval (orbit n) g = 0) → g = 0

/-- For any positive constant `c`, $c^{1/n} \to 1$ as $n \to \infty$. -/
@[category API, AMS 11 37]
lemma tendsto_const_rpow_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hcont : ContinuousAt (fun x : ℝ => c ^ x) 0 :=
    Real.continuousAt_const_rpow hc.ne'
  have h := hcont.tendsto.comp h0
  simpa [Function.comp_def] using h

/-- The truncated height is always at least $1$. -/
@[category test, AMS 11 37]
theorem hPlus_ge_one (h : ℝ) : 1 ≤ hPlus h :=
  le_max_left 1 h

/-- A constant orbit has arithmetic degree $1$. -/
@[category test, AMS 11 37]
theorem hasArithmeticDegree_const {X : Type} (h : X → ℝ) (P : X) :
    HasArithmeticDegree h (fun _ => P) 1 := by
  simpa [HasArithmeticDegree] using
    tendsto_const_rpow_inv (lt_of_lt_of_le zero_lt_one (hPlus_ge_one (h P)))

/-- A pure power degree sequence $d^n$ ($d \ge 1$) has dynamical degree $d$. -/
@[category test, AMS 11 37]
theorem hasDynamicalDegree_pow {d : ℝ} (hd : 1 ≤ d) :
    HasDynamicalDegree (fun n => d ^ n) d := by
  have hd0 : 0 ≤ d := le_trans zero_le_one hd
  have hev : (fun n : ℕ => (d ^ n) ^ ((1 : ℝ) / n)) =ᶠ[atTop] fun _ => d := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne'
    rw [← Real.rpow_natCast d n, ← Real.rpow_mul hd0]
    field_simp [hn0]
    simp
  exact tendsto_const_nhds.congr' hev.symm

/--
**The Kawaguchi–Silverman conjecture for dominant rational self-maps of $\mathbb{P}^N$ over
$\mathbb{Q}$ ([KS16, Conjecture 6(d)]).**

Let $N \ge 2$, and let $F = (F_0, \dots, F_N)$ define a dominant rational self-map
$f : \mathbb{P}^N \dashrightarrow \mathbb{P}^N$ over $\mathbb{Q}$ of degree $d \ge 1$ with first
dynamical degree $\lambda_1(f) = \delta$. If $P \in \mathbb{P}^N(\mathbb{Q})$ has a well-defined
forward orbit (avoiding the indeterminacy locus at every iterate) that is Zariski dense in
$\mathbb{P}^N$, then the arithmetic degree $\alpha_f(P)$ exists and equals $\delta$.
-/
@[category research open, AMS 11 14 37]
theorem kawaguchi_silverman_conjecture (N d : ℕ) (hN : 2 ≤ N) (hd : 1 ≤ d)
    (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ)
    (hred : IsReducedHomogeneousTuple d F)
    (hdom : IsDominantRationalMap F)
    (δ : ℝ) (hδ : HasDynamicalDegree (fun n => (iterateDegree F n : ℝ)) δ)
    (P : Fin (N + 1) → ℚ)
    (horbit : ∀ n, rawOrbit F P n ≠ 0)
    (hdense : IsZariskiDenseOrbit (rawOrbit F P)) :
    HasArithmeticDegree projWeilHeight (rawOrbit F P) δ := by
  sorry

end KawaguchiSilvermanConjecture
