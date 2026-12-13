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
# Calderón sum formula for higher-dimensional Parseval wavelet frames

*Reference:* [arxiv/2602.10766](https://arxiv.org/abs/2602.10766)
**On the Calderón sum formula for wavelet systems**
by *Ulrik Enstad, Jordy Timo van Velthoven*

**In-paper location:** Conjecture 1.1 (Page 1), Section 1 "Introduction".

**OpenConjecture ID:** 440 ([OpenConjecture](https://github.com/davisrbr/conjectures-arxiv))

For $A, P \in \mathrm{GL}(d, \mathbb{R})$ and $\psi \in L^2(\mathbb{R}^d)$, the wavelet system
associated to the dilation matrix $A$, translation matrix $P$, and mother wavelet $\psi$ is
$$\bigl\{|\det(A)|^{-j/2}\,\psi(A^{-j} \cdot - Pk)\bigr\}_{j \in \mathbb{Z},\; k \in \mathbb{Z}^d}. \tag{1.1}$$
Bownik [Conj. 1 in Bo17; OP 3.3 in Bo20] and Speegle [Sp03] conjectured that whenever this
family is a Parseval frame for $L^2(\mathbb{R}^d)$, the **Calderón sum formula** holds for
almost every $\xi \in \mathbb{R}^d$:
$$\sum_{j \in \mathbb{Z}} \bigl|\widehat{\psi}\bigl((A^t)^j\xi\bigr)\bigr|^2 = |\det(P)|. \tag{1.2}$$
Here the conjecture covers the orthonormal basis case as a special case (see paper text above
Conjecture 1.1). Enstad and van Velthoven establish (1.2) under the Bessel orbit condition
$\psi \in \mathcal{B}_\pi$ (Theorem 1.2), but the general case for all $\psi \in L^2(\mathbb{R}^d)$
is open.

**Fourier convention.** For $\psi \in L^2(\mathbb{R}^d)$ we use the $L^2$ Plancherel extension
of Mathlib's `Real.fourierIntegral` (notation `𝓕`), accessed via `MeasureTheory.Lp.fourierTransformₗᵢ`.
The integral formula $\hat{f}(\xi) = \int f(x)\,e^{-2\pi i\langle x,\xi\rangle}\,dx$ defines `𝓕` on
$L^1 \cap L^2$; for general $L^2$ functions the Plancherel extension is used (applying `𝓕` to
the `Lp` representative via `MemLp.toLp`). The convention matches the paper, so the constant
$|\det P|$ requires no adjustment.

**Dilation sign.** The normalization $|\det A|^{-j/2}\psi(A^{-j}\cdot - Pk)$ is unitary on
$L^2$: the substitution $u = A^{-j}x$ gives $\|\psi_{j,k}\|_2 = \|\psi\|_2$ for every $j$,
consistent with Parseval frame membership. This matches the unitary representation of page 2 of
the paper. (The paper's displayed formula (1.1) writes $A^j$, but the correspondence with the
unitary representation (1.3) on the following line shows the correct sign is $A^{-j}$.)

**The case $d = 0$.** For $d=0$ the frame hypothesis is vacuously false (the system is an
infinite repetition of the same element), so the conjecture is vacuously true; no positivity
hypothesis on $d$ is needed.
-/

@[expose] public section

open MeasureTheory Real Matrix
open scoped FourierTransform

namespace Arxiv.«2602.10766»

variable {d : ℕ}

/-- The wavelet element $\psi_{j,k}(x) := |\det(A)|^{-j/2}\,\psi(A^{-j} x - Pk)$
for $j \in \mathbb{Z}$ and $k \in \mathbb{Z}^d$. The factor $|\det A|^{-j/2}$ with the
inverse dilation $A^{-j}$ gives an $L^2$-isometric family: $\|\psi_{j,k}\|_2 = \|\psi\|_2$. -/
noncomputable def waveletFun
    (A P : GL (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (j : ℤ) (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x =>
    |(A.val.det : ℝ)| ^ (-(j : ℝ) / 2) *
      ψ (toEuclideanLin (A ^ (-j) : GL (Fin d) ℝ).val x -
         toEuclideanLin P.val (WithLp.toLp 2 (fun i => (k i : ℝ))))

/-- **Calderón sum formula for Parseval wavelet frames** (Conjecture 1.1 of [2602.10766],
citing Bownik [Conj. 1 in Bo17; OP 3.3 in Bo20] and Speegle [Sp03]).

Let $A, P \in \mathrm{GL}(d, \mathbb{R})$ and $\psi \in L^2(\mathbb{R}^d)$.
If the wavelet system $\{|\det(A)|^{-j/2}\,\psi(A^{-j} \cdot - Pk)\}_{j \in \mathbb{Z}, k \in \mathbb{Z}^d}$
is a Parseval frame for $L^2(\mathbb{R}^d)$ — that is, for all square-integrable $f$,
$$\sum_{j \in \mathbb{Z},\, k \in \mathbb{Z}^d}
  \Bigl(\int f(x)\,\psi_{j,k}(x)\,\mathrm{d}x\Bigr)^2 = \int |f(x)|^2\,\mathrm{d}x,$$
then the Calderón sum formula holds: for almost every $\xi \in \mathbb{R}^d$,
$$\sum_{j \in \mathbb{Z}} \bigl|\widehat{\psi}\bigl((A^t)^j\xi\bigr)\bigr|^2 = |\det(P)|.$$

Here $\hat\psi$ is the $L^2$ Plancherel extension of the Fourier transform, applied to the
`Lp`-representative of $\psi$ via `MeasureTheory.MemLp.toLp` and `MeasureTheory.Lp.fourierTransformₗᵢ`.
The convention matches the paper, so the constant $|\det P|$ is unmodified. -/
@[category research open, AMS 42]
theorem calderon_sum_formula
    (A P : GL (Fin d) ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : MemLp ψ 2 volume)
    -- Parseval frame condition at the integral level:
    -- for all square-integrable f, ∑_{j,k} (∫ f · ψ_{j,k})² = ∫ f²
    (hframe : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), MemLp f 2 volume →
        ∑' (jk : ℤ × (Fin d → ℤ)),
          (∫ x, f x * waveletFun A P ψ jk.1 jk.2 x ∂volume) ^ 2 =
        ∫ x, f x ^ 2 ∂volume) :
    -- Calderón sum formula holds for a.e. ξ:
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin d) ∂volume,
      ∑' j : ℤ,
        ‖(𝓕 (MemLp.toLp (fun x => (ψ x : ℂ)) hψ.ofReal))
            (toEuclideanLin (A ^ j : GL (Fin d) ℝ).val.transpose ξ)‖ ^ 2 =
        |(P.val.det : ℝ)| := by
  sorry

end Arxiv.«2602.10766»
