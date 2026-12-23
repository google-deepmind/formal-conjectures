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
# Pólya's conjecture on Dirichlet and Neumann Laplacian eigenvalues

Let $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) be a bounded nonempty open set, let
$0 < \lambda_1(\Omega) \le \lambda_2(\Omega) \le \cdots$ be the eigenvalues of the Dirichlet
Laplacian $-\Delta$ on $\Omega$, and let
$0 = \mu_0(\Omega) \le \mu_1(\Omega) \le \cdots$ be the eigenvalues of the Neumann Laplacian
$-\Delta$ on $\Omega$, counted with multiplicity and characterized variationally via the
Courant–Fischer–Weyl min-max principle.

**Pólya's conjecture** [Po54, Po61; FLPS23, Remark 1.1, eq. (1.7)] asserts that for every
$k \ge 1$ (Dirichlet) and every $k \ge 0$ (Neumann),
$$\mu_k(\Omega) \le \frac{4\pi^2}{(\omega_d \cdot |\Omega|)^{2/d}} \, k^{2/d}
  \le \lambda_k(\Omega),$$
where $\omega_d = \operatorname{vol}(B_d(0, 1))$ is the volume of the $d$-dimensional unit ball
and $|\Omega|$ is the Lebesgue measure of $\Omega$.

Pólya [Po61] proved the conjecture for all domains that tile $\mathbb{R}^d$ by translations, and
Filonov–Levitin–Polterovich–Sher [FLPS23] proved the Dirichlet conjecture for all Euclidean balls
and the Neumann conjecture for the disk; both inequalities remain open for general bounded open
domains in dimension $d \ge 2$.

*References:*
* [FLPS23] N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's conjecture for
  Euclidean balls*, Invent. Math. 234 (2023), 129–169, Remark 1.1, eq. (1.7),
  [doi:10.1007/s00222-023-01198-1](https://doi.org/10.1007/s00222-023-01198-1).
* [Po54] G. Pólya, *Mathematics and Plausible Reasoning*, Princeton University Press (1954).
* [Po61] G. Pólya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) 11
  (1961), 419–433.
-/

@[expose] public section

open MeasureTheory Spectral

namespace PolyaEigenvalueConjecture

/-- The Weyl leading-term threshold $\frac{4\pi^2}{(\omega_d \cdot |\Omega|)^{2/d}} k^{2/d}$
appearing in Pólya's conjecture [FLPS23, eq. (1.7)]. -/
noncomputable def polyaBound {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) : ℝ :=
  (4 * Real.pi ^ 2) /
      (((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
        (volume Ω).toReal) ^ ((2 : ℝ) / (d : ℝ))) *
    (k : ℝ) ^ ((2 : ℝ) / (d : ℝ))

/-- **Pólya's Conjecture — Dirichlet case** [Po54; FLPS23, Remark 1.1, eq. (1.7)].
For every dimension $d \ge 1$, every bounded nonempty open set $\Omega \subset \mathbb{R}^d$, and
every $k \ge 1$,
$$\lambda_k(\Omega) \ge \frac{4\pi^2}{(\omega_d \cdot |\Omega|)^{2/d}} \, k^{2/d}.$$ -/
@[category research open, AMS 35 58]
theorem polya_eigenvalue_conjecture {d : ℕ} (hd : 1 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (k : ℕ) (hk : 1 ≤ k) :
    polyaBound Ω k ≤ dirichletEigenvalue Ω k := by
  sorry

/-- **Pólya's Conjecture — Neumann case** [Po61; FLPS23, Remark 1.1, eq. (1.7)].
For every dimension $d \ge 1$, every bounded nonempty open set $\Omega \subset \mathbb{R}^d$, and
every $k \ge 0$,
$$\mu_k(\Omega) \le \frac{4\pi^2}{(\omega_d \cdot |\Omega|)^{2/d}} \, k^{2/d}.$$ -/
@[category research open, AMS 35 58]
theorem polya_eigenvalue_conjecture.variants.neumann {d : ℕ} (hd : 1 ≤ d)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (k : ℕ) :
    neumannEigenvalue Ω k ≤ polyaBound Ω k := by
  sorry

end PolyaEigenvalueConjecture
