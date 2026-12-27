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
# On the Local-Global Conjecture for Commutator Traces

*Reference:* [arXiv:2103.14594](https://arxiv.org/abs/2103.14594)
**On the Local-Global Conjecture for Commutator Traces**
by *Brooke Logan Ogrodnik*
-/

@[expose] public section

namespace Arxiv.«2103.14594»

/-- The level-2 principal congruence subgroup $\Gamma(2)$ of $\mathrm{SL}_2(\mathbb{Z})$: the
matrices that reduce to the identity modulo $2$. -/
def gamma2 : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2))).ker

/-- The commutator subgroup $\Gamma(2)'$ of $\Gamma(2)$. -/
def gamma2Commutator : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  ⁅gamma2, gamma2⁆

/-- The trace set $\mathrm{Tr}(\Gamma(2)')$: the integers that occur as the trace of an element of
$\Gamma(2)'$. -/
def traceSet : Set ℤ :=
  {t | ∃ g ∈ gamma2Commutator, (g : Matrix (Fin 2) (Fin 2) ℤ).trace = t}

/-- An integer `t` is *admissible* if it is a trace of an element of $\Gamma(2)'$ modulo `q` for
every $q \ge 1$, that is, there is no local obstruction to `t` being a trace. -/
def IsAdmissible (t : ℤ) : Prop :=
  ∀ q : ℕ, 0 < q → ∃ g ∈ gamma2Commutator, ((g : Matrix (Fin 2) (Fin 2) ℤ).trace : ZMod q) = t

/-- **Conjecture 1.8** (Ogrodnik). The only admissible integers that are not the trace of an
element of $\Gamma(2)'$ are $-1006$, $-1726$, $-2558$ and $-4718$. The paper verifies this for
$|t| < 10^6$. -/
@[category research open, AMS 11 20]
theorem admissible_not_trace_iff :
    {t : ℤ | IsAdmissible t ∧ t ∉ traceSet} = {-1006, -1726, -2558, -4718} := by
  sorry

end Arxiv.«2103.14594»
