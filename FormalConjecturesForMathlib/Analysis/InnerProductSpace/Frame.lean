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

import Mathlib
import FormalConjectures.Util.Attributes

open scoped InnerProductSpace

/-!
# Parseval frames in Hilbert spaces

A **Parseval frame** (also called a *tight frame with bound 1*) for a Hilbert space `H` over
`𝕜` is an indexed family `g : ι → H` satisfying the Parseval identity
$$\sum_{i \in \iota} \|\langle f, g_i\rangle_\mathtt{𝕜}\|^2 = \|f\|^2 \quad \forall f \in H.$$
Every orthonormal basis is a Parseval frame; more generally, Parseval frames arise naturally
in wavelet theory, Gabor analysis, and compressed sensing.
-/

/-- A family `g : ι → H` in a Hilbert space `H` over `𝕜` is a **Parseval frame** if the
Parseval identity $\sum_{i} \|\langle f, g_i\rangle\|^2 = \|f\|^2$ holds for every $f \in H$.

This generalises orthonormal bases: an ONB is a Parseval frame, but Parseval frames need not
have orthonormal or even unit-norm elements. -/
def IsParsevalFrame {𝕜 H ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (g : ι → H) : Prop :=
  ∀ f : H, ∑' i, ‖⟪f, g i⟫_𝕜‖ ^ 2 = ‖f‖ ^ 2

section Sanity

/-- Every finite orthonormal basis of a Hilbert space is a Parseval frame.
Follows directly from `OrthonormalBasis.sum_sq_norm_inner_left`. -/
@[category test, AMS 46]
theorem isParsevalFrame_of_fintype_orthonormalBasis {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 H) : IsParsevalFrame (𝕜 := 𝕜) b := by
  unfold IsParsevalFrame
  intro f
  rw [tsum_fintype]
  exact b.sum_sq_norm_inner_left f

end Sanity
