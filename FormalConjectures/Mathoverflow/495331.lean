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
# Mathoverflow 495331

Given arbitrary $1 \le n \le m \le \infty$, is there a unital associative von Neumann regular ring
$R$ with right global dimension $\mathrm{r.gldim}(R) = n$ and left global dimension
$\mathrm{l.gldim}(R) = m$?

The question was posed on May 28, 2025 (unedited, with one comment by Yemon Choi asking whether
tensor-product arguments apply), motivated by Kaplansky's 1958 $(1, 2)$ example, Osofsky's 1968
consistency and cardinal-bound results, and Jategaonkar's 1969 non-regular examples. The answer is
**yes** unconditionally in ZFC across all $1 \le n \le m \le \infty$ (without any
continuum-hypothesis assumption, determining the complete joint global-dimension spectrum
$\{(0, 0)\} \cup \{(n, m) : 1 \le n, m \le \infty\}$ of von Neumann regular rings) and attaining
the sharp minimum ZFC cardinality $|R| = \aleph_d$ for $(1, d + 1)$ ($d \ge 0$).

*Reference:* [mathoverflow/495331](https://mathoverflow.net/questions/495331) asked by
[*Guillerme C. Cruz*](https://mathoverflow.net/users/480607/guillerme-c-cruz)
-/

@[expose] public section

namespace Mathoverflow495331

open CategoryTheory CategoryTheory.Abelian

universe u

/-- A ring `R` is von Neumann regular if for every `a : R` there exists `x : R` with
`a * x * a = a`. -/
def IsVonNeumannRegular (R : Type u) [Ring R] : Prop :=
  ∀ a : R, ∃ x : R, a * x * a = a

/-- The left global dimension of `R : Type u` in `ℕ∞`, defined as the supremum of all `k : ℕ` for
which there exist left `R`-modules `M, N : ModuleCat.{u} R` with `Ext_R^k(M, N)` nontrivial. -/
noncomputable def leftGlobalDim (R : Type u) [Ring R] : ℕ∞ :=
  let _ : HasExt.{u} (ModuleCat.{u} R) := hasExt_of_enoughProjectives.{u} (ModuleCat.{u} R)
  ⨆ (M : ModuleCat.{u} R) (N : ModuleCat.{u} R) (k : ℕ) (_ : Nontrivial (Ext.{u} M N k)), (k : ℕ∞)

/-- The right global dimension of `R : Type u` in `ℕ∞`, defined as the left global dimension of
the opposite ring `Rᵐᵒᵖ`. -/
noncomputable def rightGlobalDim (R : Type u) [Ring R] : ℕ∞ :=
  leftGlobalDim.{u} Rᵐᵒᵖ

set_option linter.style.formal_proof_palomar false in
/--
Given arbitrary $1 \le n \le m \le \infty$, there exists a unital von Neumann regular ring
$R : \mathrm{Type}\ u$ with right global dimension $\mathrm{r.gldim}(R) = n$ and left global
dimension $\mathrm{l.gldim}(R) = m$.
-/
@[category research solved, question, AMS 3 16 18, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-495331/blob/d285c54439bc82b0e8983438c2c341bec75091dc/Mathoverflow495331.lean#L6632"]
theorem mathoverflow_495331 (n m : ℕ∞) (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∃ (R : Type u) (_ : Ring R),
      IsVonNeumannRegular R ∧ rightGlobalDim.{u} R = n ∧ leftGlobalDim.{u} R = m := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Sharp ZFC minimum cardinality companion: for every integer $d \ge 0$ and every universe `u`, there
exists a unital von Neumann regular ring $R : \mathrm{Type}\ u$ of cardinality $|R| = \aleph_d$
with every right ideal countably generated, $\mathrm{r.gldim}(R) = 1$, and
$\mathrm{l.gldim}(R) = d + 1$.
-/
@[category research solved, AMS 3 16 18, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-495331/blob/d285c54439bc82b0e8983438c2c341bec75091dc/Mathoverflow495331.lean#L6641"]
theorem mathoverflow_495331.variants.sharp_card (d : ℕ) :
    ∃ (R : Type u) (_ : Ring R),
      IsVonNeumannRegular R ∧
      (∀ I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ,
        ∃ a : ℕ → Rᵐᵒᵖ, (∀ n, a n ∈ I) ∧ ∀ x ∈ I, x ∈ Submodule.span Rᵐᵒᵖ (Set.range a)) ∧
      Cardinal.mk R = Cardinal.aleph.{u} (d : Ordinal) ∧
      rightGlobalDim.{u} R = 1 ∧
      leftGlobalDim.{u} R = ((d + 1 : ℕ) : ℕ∞) := by
  sorry

end Mathoverflow495331

end
