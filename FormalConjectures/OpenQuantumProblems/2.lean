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
# Open Quantum Problem 2: Undistillability implies PPT?

Every bipartite quantum state with positive partial transpose (PPT) is undistillable. Open
Quantum Problem 2 asks whether the converse holds: does undistillability imply PPT, or do
negative-partial-transpose (NPT) bound entangled states exist?

By the Horodecki–Dür–Cirac–Lewenstein–Sanpera reduction, the conjecture is equivalent to asking
whether every NPT Werner state is $k$-copy distillable for some $k \ge 1$. For $k = 3$ copies,
the partial-transpose witness on a test matrix $C$ reduces to the cubic form
$q(a, C) = t_0(C) - a\,t_1(C) + a^2 t_2(C) - a^3 t_3(C)$ on rank-at-most-two operators.

*References:*
- [Open Quantum Problems, Problem 2](https://oqp.iqoqi.oeaw.ac.at/undistillability-implies-ppt)
- [Formal Conjectures issue #3402](https://github.com/google-deepmind/formal-conjectures/issues/3402)
- [KW05] O. Krüger and R. F. Werner, *Some Open Problems in Quantum Information Theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005).
- [HHH98] M. Horodecki, P. Horodecki, and R. Horodecki,
  *Mixed-state entanglement and distillation: Is there a "bound" entanglement in nature?*,
  Phys. Rev. Lett. 80, 5239 (1998), [arXiv:quant-ph/9801069](https://arxiv.org/abs/quant-ph/9801069).
- [DCLB00] W. Dür, J. I. Cirac, M. Lewenstein, and D. Bruß,
  *Distillability and partial transposition in bipartite systems*,
  Phys. Rev. A 61, 062313 (2000), [arXiv:quant-ph/9910022](https://arxiv.org/abs/quant-ph/9910022).
- [DSST00] D. P. DiVincenzo, P. W. Shor, J. A. Smolin, B. M. Terhal, and A. V. Thapliyal,
  *Evidence for bound entangled states with negative partial transpose*,
  Phys. Rev. A 61, 062312 (2000), [arXiv:quant-ph/9910026](https://arxiv.org/abs/quant-ph/9910026).
- [MB26] I. MacCormack and N. Bao, *Three-copy Werner state distillability* (`oqp-batch-2026`),
  [GitHub](https://github.com/physical-superintelligence/oqp-batch-2026/tree/7049357c42a8fe85262da08fdc10d57b4d9e67a0/oqp02-three-copy-werner) (2026).
- [Liu's exact certificate for the dimension-four endpoint](https://github.com/GLiuax/d4-three-copy-werner/tree/2ba792faf30ba677b0b61ab319fa049ea002c307).
- [Su26] Mar Allen P. Sugui,
  [Formal Certification of Rational-Matrix Reductions and Uniform Certificate Blocks for Three Copies of the Werner State in Lean 4](https://github.com/mariyaholic/lean-fc-proofs/blob/9a643f2b87f370281c84333e764d6b6edcaa968b/docs/werner-3copy-certify/werner-3copy-certify.pdf),
  2026.
-/

@[expose] public section

open scoped BigOperators

namespace OpenQuantumProblem2

/- ## Bipartite states, partial transpose, and distillability -/

/-- A complex matrix is positive semidefinite if it is Hermitian and every quadratic form
$\langle v, M v \rangle$ has nonnegative real part. -/
def IsPosSemidef {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : Prop :=
  M.IsHermitian ∧ ∀ v : ι → ℂ, 0 ≤ (∑ p, ∑ q, star (v p) * M p q * v q).re

/-- A bipartite density matrix on $\mathbb{C}^d \otimes \mathbb{C}^d$: positive semidefinite
and of trace $1$. -/
def IsBipartiteState (d : ℕ) (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Prop :=
  IsPosSemidef ρ ∧ ρ.trace = 1

/-- Partial transpose on the first subsystem:
$\langle i, j | \rho^{T_A} | k, l \rangle = \langle k, j | \rho | i, l \rangle$. -/
def partialTransposeA {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun p q => ρ (q.1, p.2) (p.1, q.2)

/-- A bipartite state has positive partial transpose (PPT) if $\rho^{T_A} \ge 0$. -/
def IsPPT {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Prop :=
  IsPosSemidef (partialTransposeA ρ)

/-- The $k$-fold tensor power $\rho^{\otimes k}$ acting on
$(\mathbb{C}^d)^{\otimes k} \otimes (\mathbb{C}^d)^{\otimes k}$. -/
def tensorPower {d : ℕ} (k : ℕ) (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix ((Fin k → Fin d) × (Fin k → Fin d)) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ :=
  fun p q => ∏ r : Fin k, ρ (p.1 r, p.2 r) (q.1 r, q.2 r)

/-- Partial transpose on Alice's $k$-copy register of a $k$-copy bipartite operator. -/
def partialTransposeACopy {d k : ℕ}
    (M : Matrix ((Fin k → Fin d) × (Fin k → Fin d)) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ) :
    Matrix ((Fin k → Fin d) × (Fin k → Fin d)) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ :=
  fun p q => M (q.1, p.2) (p.1, q.2)

/-- A state $\rho$ is $k$-copy distillable (Horodecki criterion) if there exists a bipartite
vector $|\psi\rangle \in (\mathbb{C}^d)^{\otimes k} \otimes (\mathbb{C}^d)^{\otimes k}$ of
Schmidt rank at most $2$ such that $\langle \psi | (\rho^{\otimes k})^{T_A} | \psi \rangle < 0$. -/
def IsKCopyDistillable (d k : ℕ) (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Prop :=
  ∃ (a₁ a₂ b₁ b₂ : (Fin k → Fin d) → ℂ),
    let ψ : (Fin k → Fin d) × (Fin k → Fin d) → ℂ :=
      fun p => a₁ p.1 * b₁ p.2 + a₂ p.1 * b₂ p.2
    (∑ p, ∑ q, star (ψ p) * partialTransposeACopy (tensorPower k ρ) p q * ψ q).re < 0

/-- A bipartite state is distillable if it is $k$-copy distillable for some $k \ge 1$. -/
def IsDistillable (d : ℕ) (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ IsKCopyDistillable d k ρ

/-- The maximally mixed state $\frac{1}{d^2} I$ is invariant under partial transpose. -/
@[category test, AMS 15 81]
theorem partialTransposeA_one (d : ℕ) :
    partialTransposeA (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases h1 : i = k <;> by_cases h2 : j = l <;>
    simp [partialTransposeA, Matrix.one_apply, h1, h2, eq_comm]

/-- **Open Quantum Problem 2 (Undistillability implies PPT?):**
Every undistillable bipartite quantum state in finite dimension $d \ge 2$ has positive partial
transpose (equivalently, no NPT bound entangled state exists). -/
@[category research open, question, AMS 15 47 81]
theorem undistillability_implies_ppt :
    ∀ (d : ℕ), 2 ≤ d →
      ∀ (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
        IsBipartiteState d ρ → ¬ IsDistillable d ρ → IsPPT ρ := by
  sorry

/- ## Three-copy Werner rational-dyad reductions -/

/-- Index type for three copies of a $d$-dimensional local register. -/
abbrev ThreeCopyIndex (d : ℕ) := Fin d × Fin d × Fin d

/-- Rational test matrix on three local copies. -/
abbrev RatTestMatrix (d : ℕ) := ThreeCopyIndex d → ThreeCopyIndex d → ℚ

/-- Squared Frobenius norm $t_0(c)$ of a three-copy rational test matrix. -/
def t0 {d : ℕ} (c : RatTestMatrix d) : ℚ :=
  ∑ p : ThreeCopyIndex d, ∑ q : ThreeCopyIndex d, c p q * c p q

/-- Sum of squared one-site partial traces $t_1(c)$. -/
def t1 {d : ℕ} (c : RatTestMatrix d) : ℚ :=
  (∑ j : Fin d, ∑ k : Fin d, ∑ b : Fin d, ∑ e : Fin d,
      (∑ i : Fin d, c (i, j, k) (i, b, e)) ^ 2) +
  (∑ i : Fin d, ∑ k : Fin d, ∑ a : Fin d, ∑ e : Fin d,
      (∑ j : Fin d, c (i, j, k) (a, j, e)) ^ 2) +
  (∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin d, ∑ b : Fin d,
      (∑ k : Fin d, c (i, j, k) (a, b, k)) ^ 2)

/-- Sum of squared two-site partial traces $t_2(c)$. -/
def t2 {d : ℕ} (c : RatTestMatrix d) : ℚ :=
  (∑ k : Fin d, ∑ e : Fin d, (∑ i : Fin d, ∑ j : Fin d, c (i, j, k) (i, j, e)) ^ 2) +
  (∑ j : Fin d, ∑ b : Fin d, (∑ i : Fin d, ∑ k : Fin d, c (i, j, k) (i, b, k)) ^ 2) +
  (∑ i : Fin d, ∑ a : Fin d, (∑ j : Fin d, ∑ k : Fin d, c (i, j, k) (a, j, k)) ^ 2)

/-- Squared full trace $t_3(c)$. -/
def t3 {d : ℕ} (c : RatTestMatrix d) : ℚ :=
  (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, c (i, j, k) (i, j, k)) ^ 2

/-- The three-copy Werner partial-transpose cubic form
$q(a, c) = t_0(c) - a\,t_1(c) + a^2 t_2(c) - a^3 t_3(c)$. -/
def wernerForm {d : ℕ} (a : ℚ) (c : RatTestMatrix d) : ℚ :=
  t0 c - a * t1 c + a ^ 2 * t2 c - a ^ 3 * t3 c

/-- A rational test matrix has rank at most $2$ if it is a sum of two rational outer products. -/
def RankAtMostTwo {d : ℕ} (c : RatTestMatrix d) : Prop :=
  ∃ u₁ v₁ u₂ v₂ : ThreeCopyIndex d → ℚ,
    ∀ p q, c p q = u₁ p * v₁ q + u₂ p * v₂ q

/-- Rational three-copy distillability predicate for Werner swap parameter $a = -\beta$. -/
def ThreeCopyRatDistillable (d : ℕ) (a : ℚ) : Prop :=
  ∃ c : RatTestMatrix d, RankAtMostTwo c ∧ wernerForm a c < 0

/-- Mean two-site cut form $t_0(c) - \frac{1}{6}(t_1(c) + t_2(c)) + \frac{1}{4} t_3(c)$. -/
def cutAverage {d : ℕ} (c : RatTestMatrix d) : ℚ :=
  t0 c - (1 / 6 : ℚ) * (t1 c + t2 c) + (1 / 4 : ℚ) * t3 c

/-- **Three-copy Werner threshold reduction:** for every $d \ge 2$, nonnegativity of the endpoint
form $q(1/2, c)$ on rational rank-at-most-two matrices implies that rational three-copy
distillability holds precisely for $a > 1/2$. See [MB26] and [Su26]. -/
@[category research solved, AMS 15 81,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000089&version=1",
  formal_proof using lean4 at
    "https://github.com/mariyaholic/lean-fc-proofs/blob/9a643f2b87f370281c84333e764d6b6edcaa968b/lean/werner-3copy-certify/Werner3CopyCertify.lean#L46"]
theorem threeCopy_threshold_of_endpoint (d : ℕ) (hd : 2 ≤ d)
    (he : ∀ c : RatTestMatrix d, RankAtMostTwo c → 0 ≤ wernerForm (1 / 2) c) (a : ℚ) :
    (1 / 2 : ℚ) < a ↔ ThreeCopyRatDistillable d a := by
  sorry

/-- **Sharp three-copy Werner lower curve:** for every $d \ge 2$ and $0 \le a \le 1/2$, assuming
both the endpoint inequality and nonnegativity of `cutAverage` on rank-at-most-two matrices,
$q(a, c) \ge (1 - 2a)(1 - a)^2 t_0(c)$ for all rank-at-most-two $c$, attained with $t_0(c) = 2$.
See [MB26] and [Su26]. -/
@[category research solved, AMS 15 81,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000089&version=1",
  formal_proof using lean4 at
    "https://github.com/mariyaholic/lean-fc-proofs/blob/9a643f2b87f370281c84333e764d6b6edcaa968b/lean/werner-3copy-certify/Werner3CopyCertify.lean#L67"]
theorem threeCopy_sharp_curve_of_endpoint_and_cuts (d : ℕ) (hd : 2 ≤ d)
    (he : ∀ c : RatTestMatrix d, RankAtMostTwo c → 0 ≤ wernerForm (1 / 2) c)
    (hcut : ∀ c : RatTestMatrix d, RankAtMostTwo c → 0 ≤ cutAverage c)
    (a : ℚ) (ha : 0 ≤ a) (hb : a ≤ 1 / 2) :
    (∀ c : RatTestMatrix d, RankAtMostTwo c →
        (1 - 2 * a) * (1 - a) ^ 2 * t0 c ≤ wernerForm a c) ∧
      ∃ c : RatTestMatrix d, RankAtMostTwo c ∧ t0 c = 2 ∧
        wernerForm a c = 2 * ((1 - 2 * a) * (1 - a) ^ 2) := by
  sorry

/-- At $a = 1/2$, the three-copy Werner form is nonnegative on rational test matrices of rank
at most $2$ in dimension $4$. This is the rational restriction of the complex endpoint theorem
of MacCormack and Bao [MB26], based on Liu's exact certificate. Both Lean theorems above assume
endpoint nonnegativity. Sugui's package [Su26] leaves the extension from rational dyads to
complex tests outside its scope. -/
@[category research solved, AMS 15 81]
theorem threeCopy_endpoint_dim4 :
    ∀ c : RatTestMatrix 4, RankAtMostTwo c → 0 ≤ wernerForm (1 / 2) c := by
  sorry

end OpenQuantumProblem2
