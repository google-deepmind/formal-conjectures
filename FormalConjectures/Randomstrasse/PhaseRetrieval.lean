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
# Stability of real phase retrieval

Problem 20 of Randomstrasse 101. A matrix $A \in \mathbb{R}^{N \times M}$ with rows
$a_1, \dots, a_N$ is injective for phase retrieval when $x$ is determined up to sign by the
moduli $|Ax|$. For a set $S$ of rows write $A_S$ for the corresponding submatrix. The stability
parameter of Balan and Wang is
$$\omega(A) = \min_{S \subseteq [N] \,:\, \operatorname{rank}(A_{S^c}) < M} \sigma_M(A_S),$$
where $\sigma_M$ is the $M$-th singular value. The source writes the rank threshold as $n$;
we interpret it as the ambient dimension $M$. Here $\operatorname{rank}(A_{S^c}) < M$ says that
the rows outside $S$ do not span $\mathbb{R}^M$, and
$\sigma_M(A_S) = \min_{\|x\| = 1} \bigl(\sum_{k \in S} \langle a_k, x \rangle^2\bigr)^{1/2}$.

The complement property states that $A$ is injective for phase retrieval if and only if
$\omega(A) > 0$. Conjecture 20 says that at the critical number $N = 2M - 1$ of measurements the
parameter $\omega(A)$ is exponentially small in $M$. Shmalo and Häggblom obtained the Gaussian
analogue, where $-M^{-1} \log \omega(A) \to \log 4$ in probability.

*References:*
- [Randomstrasse101: Open Problems of 2025](https://arxiv.org/abs/2603.29571), Conjecture 20.
- [Randomstrasse 101, Problems 19–21](https://randomstrasse101.math.ethz.ch/posts/StablePhaseRetrieval/).
- [R. Balan and Y. Wang, *Invertibility and robustness of phaseless reconstruction*,
  Appl. Comput. Harmon. Anal. **38** (2015), 469–488](https://arxiv.org/abs/1308.4718).
- [A. S. Bandeira, J. Cahill, D. G. Mixon and A. A. Nelson, *Saving phase: injectivity and
  stability for phase retrieval*,
  Appl. Comput. Harmon. Anal. **37** (2014), 106–125](https://arxiv.org/abs/1302.4618).
- [Y. Shmalo, *Extreme least singular values of Gaussian row submatrices and a phase retrieval
  stability problem*](https://arxiv.org/abs/2607.06249).
- [C. E. Häggblom, *Gaussian critical-threshold instability in real phase
  retrieval*](https://arxiv.org/abs/2609.28198).
-/

@[expose] public section

namespace PhaseRetrieval

/-- The Balan–Wang stability parameter $\omega(A)$ of the matrix with rows $A_1, \dots, A_N$:
the infimum, over sets $S$ of rows whose complement does not span $\mathbb{R}^M$ and over unit
vectors $x$, of $\bigl(\sum_{k \in S} \langle A_k, x \rangle^2\bigr)^{1/2}$. -/
noncomputable def omega {N M : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin M)) : ℝ :=
  ⨅ S : {S : Finset (Fin N) // Submodule.span ℝ (A '' ((S : Set (Fin N))ᶜ)) ≠ ⊤},
    ⨅ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1,
      Real.sqrt (∑ k ∈ S.1, inner ℝ (A k) x.1 ^ 2)

/--
**Stability of phase retrieval at $2M - 1$ measurements** (Randomstrasse 101, Conjecture 20)

There are universal constants $C > 0$ and $0 < \beta < 1$ such that for every $M > 1$ and every
$A \in \mathbb{R}^{(2M - 1) \times M}$ in which any $M$ rows span $\mathbb{R}^M$,
$$\omega(A) \le C \max_k \|A_k\| \, \beta^M,$$
where $A_k$ is the $k$-th row of $A$.
-/
@[category research open, AMS 15 42 94]
theorem phase_retrieval_stability :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ β < 1 ∧ ∀ M : ℕ, 1 < M →
      ∀ A : Fin (2 * M - 1) → EuclideanSpace ℝ (Fin M),
        (∀ T : Finset (Fin (2 * M - 1)), T.card = M →
          Submodule.span ℝ (A '' (T : Set (Fin (2 * M - 1)))) = ⊤) →
        omega A ≤ C * (⨆ k, ‖A k‖) * β ^ M := by
  sorry

/-- The stability parameter is nonnegative. -/
@[category test, AMS 15 42 94]
theorem omega_nonneg {N M : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin M)) : 0 ≤ omega A :=
  Real.iInf_nonneg fun _ => Real.iInf_nonneg fun _ => Real.sqrt_nonneg _

/-- The stability parameter is bounded by the value at any admissible set of rows and any unit
vector. -/
@[category test, AMS 15 42 94]
theorem omega_le {N M : ℕ} (A : Fin N → EuclideanSpace ℝ (Fin M)) (S : Finset (Fin N))
    (hS : Submodule.span ℝ (A '' ((S : Set (Fin N))ᶜ)) ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin M)) (hx : ‖x‖ = 1) :
    omega A ≤ Real.sqrt (∑ k ∈ S, inner ℝ (A k) x ^ 2) := by
  have hbdd : ∀ S' : Finset (Fin N),
      BddBelow (Set.range fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 =>
        Real.sqrt (∑ k ∈ S', inner ℝ (A k) y.1 ^ 2)) :=
    fun S' => ⟨0, by rintro _ ⟨y, rfl⟩; exact Real.sqrt_nonneg _⟩
  refine (ciInf_le ⟨0, ?_⟩ ⟨S, hS⟩).trans (ciInf_le (hbdd S) ⟨x, by simpa using hx⟩)
  rintro _ ⟨S', rfl⟩
  exact Real.iInf_nonneg fun _ => Real.sqrt_nonneg _

end PhaseRetrieval
