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
# The zero-product problem for Bergman Toeplitz operators

On the Hardy space, the product of two Toeplitz operators vanishes only when one symbol vanishes.
The corresponding statement on the Bergman space is known for harmonic symbols and for several
further classes. It remains open for general bounded measurable symbols.

*References:*
- [BH64] A. Brown and P. R. Halmos, *Algebraic properties of Toeplitz operators*,
  J. Reine Angew. Math. **213** (1964), 89–102.
- [AC01] P. Ahern and Ž. Čučković, *A theorem of Brown--Halmos type for Bergman space Toeplitz
  operators*, J. Funct. Anal. **187** (2001), 200–210.
- [LRY09] I. Louhichi, N. V. Rao and A. Yousef, *Two questions on products of Toeplitz operators
  on the Bergman space*, Complex Anal. Oper. Theory **3** (2009), 881–889.

*AMS classification:* 30H20, 47B35.
-/

@[expose] public section

open MeasureTheory Metric Complex
open scoped ComplexConjugate

namespace BergmanToeplitzZeroProductProblem

/-- The open unit disk. -/
noncomputable def unitDisk : Set ℂ :=
  ball (0 : ℂ) 1

/-- Normalized area measure on the unit disk. -/
noncomputable def diskAreaMeasure : Measure ℂ :=
  ENNReal.ofReal (1 / Real.pi) • volume.restrict unitDisk

/-- The Bergman reproducing kernel of the unit disk. -/
noncomputable def bergmanKernel (z w : ℂ) : ℂ :=
  1 / (1 - z * conj w) ^ 2

/-- Membership in the Bergman space $A^2(\mathbb{D})$. -/
def IsInBergmanSpace (h : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ h unitDisk ∧ MemLp h 2 diskAreaMeasure

/-- The Bergman Toeplitz operator with symbol $f$, written via the reproducing kernel. -/
noncomputable def bergmanToeplitz (f h : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w, f w * h w * bergmanKernel z w ∂diskAreaMeasure

/-- The Bergman kernel is conjugate-symmetric. -/
@[category test, AMS 30 47]
theorem bergmanKernel_conj_symm (z w : ℂ) :
    conj (bergmanKernel z w) = bergmanKernel w z := by
  simp only [bergmanKernel, map_div₀, map_one, map_pow, map_sub, map_mul, conj_conj]
  ring_nf

/-- On the diagonal, the Bergman kernel is positive for points of the unit disk. -/
@[category test, AMS 30 47]
theorem bergmanKernel_diag_pos {z : ℂ} (hz : z ∈ unitDisk) :
    0 < (bergmanKernel z z).re := by
  have hz1 : ‖z‖ < 1 := by
    simpa [unitDisk, mem_ball, dist_zero_right] using hz
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by
    nlinarith [norm_nonneg z]
  have hker : bergmanKernel z z = 1 / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    simp [bergmanKernel, mul_conj']
  rw [hker]
  have hreal : (1 / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2).re = 1 / (1 - ‖z‖ ^ 2) ^ 2 := by
    norm_cast
  rw [hreal]
  positivity

/-- The Bergman kernel with first argument $0$ is identically $1$. -/
@[category test, AMS 30 47]
theorem bergmanKernel_zero_left (w : ℂ) : bergmanKernel 0 w = 1 := by
  simp [bergmanKernel]

/-- The Toeplitz operator with zero symbol is the zero operator. -/
@[category test, AMS 30 47]
theorem bergmanToeplitz_zero_symbol (h : ℂ → ℂ) (z : ℂ) :
    bergmanToeplitz 0 h z = 0 := by
  simp [bergmanToeplitz]

/-- The Toeplitz operator vanishes on the zero function. -/
@[category test, AMS 30 47]
theorem bergmanToeplitz_zero_arg (f : ℂ → ℂ) (z : ℂ) :
    bergmanToeplitz f 0 z = 0 := by
  simp [bergmanToeplitz]

/-- The Toeplitz operator is linear in the symbol. -/
@[category test, AMS 30 47]
theorem bergmanToeplitz_smul_symbol (c : ℂ) (f h : ℂ → ℂ) (z : ℂ) :
    bergmanToeplitz (fun w => c * f w) h z = c * bergmanToeplitz f h z := by
  simp only [bergmanToeplitz]
  have hfun :
      (fun w => c * f w * h w * bergmanKernel z w) =
        fun w => c * (f w * h w * bergmanKernel z w) := by
    funext w
    ring
  rw [hfun, integral_const_mul]

/--
The zero-product problem for Toeplitz operators on the Bergman space. If $f,g \in L^\infty(\mathbb{D})$
and $T_f T_g = 0$ on $A^2(\mathbb{D})$, must $f = 0$ or $g = 0$ almost everywhere?
-/
@[category research open, question, AMS 30 47]
theorem bergman_toeplitz_zero_product_problem :
    ∀ f g : ℂ → ℂ, MemLp f ⊤ diskAreaMeasure → MemLp g ⊤ diskAreaMeasure →
      (∀ h : ℂ → ℂ, IsInBergmanSpace h → ∀ z ∈ unitDisk,
        bergmanToeplitz f (bergmanToeplitz g h) z = 0) →
          f =ᵐ[diskAreaMeasure] 0 ∨ g =ᵐ[diskAreaMeasure] 0 := by
  sorry

end BergmanToeplitzZeroProductProblem
