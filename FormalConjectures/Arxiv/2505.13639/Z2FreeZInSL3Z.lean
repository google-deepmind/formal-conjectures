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
# A subgroup $\mathbb{Z}^2 * \mathbb{Z}$ in $\mathrm{SL}_3(\mathbb{Z})$

Douba, Kubrak and Tsouvalas show that every lattice in $\mathrm{SL}_3(k)$, for $k$ a nonarchimedean
local field, contains an undistorted subgroup isomorphic to the free product
$\mathbb{Z}^2 * \mathbb{Z}$. They note that for $\mathrm{SL}_3(\mathbb{Z})$ the existence of such a
subgroup remains open.

*Reference:* [arxiv/2505.13639](https://arxiv.org/abs/2505.13639)
**Ping-pong in the projective plane over a nonarchimedean field**
by *Sami Douba, Dmitry Kubrak, Konstantinos Tsouvalas*
-/

@[expose] public section

namespace Arxiv.«2505.13639»

/-- Open question: does $\mathrm{SL}_3(\mathbb{Z})$ contain a subgroup isomorphic to the free
product $\mathbb{Z}^2 * \mathbb{Z}$? -/
@[category research open, question, AMS 20]
theorem exists_subgroup_z2_free_z_sl3z :
    ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ),
      Nonempty (H ≃* (Monoid.Coprod (Multiplicative (ℤ × ℤ)) (Multiplicative ℤ))) := by
  sorry

end Arxiv.«2505.13639»
