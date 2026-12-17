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
# Erdős Problem 1172

*References:*
- [erdosproblems.com/1172](https://www.erdosproblems.com/1172)
- [ErRa56] Erdős, P. and Rado, R., *A partition calculus in set theory*.
  Bull. Amer. Math. Soc. (1956), 427–489.

This file states the three partition questions under GCH. The fourth question asks for
consistency with GCH and is not included here.
-/

@[expose] public section

open Cardinal Ordinal

namespace Erdos1172

/--
**Erdős–Hajnal Problem 1172, Part 1.** Does GCH imply
$\omega_3 \to (\omega_2, \omega_1 + 2)^2$.
-/
@[category research open, question, AMS 5]
theorem erdos_1172.part1 :
    GCH → OrdinalRamsey (ω_ 3) (ω_ 2) (ω_ 1 + 2) := by
  sorry

/--
**Erdős–Hajnal Problem 1172, Part 2.** Does GCH imply
$\omega_3 \to (\omega_2 + \omega_1, \omega_2 + \omega)^2$.
-/
@[category research open, question, AMS 5]
theorem erdos_1172.part2 :
    GCH → OrdinalRamsey (ω_ 3) (ω_ 2 + ω_ 1) (ω_ 2 + ω) := by
  sorry

/--
**Erdős–Hajnal Problem 1172, Part 3.** Does GCH imply
$\omega_2 \to (\omega_1^{\omega+2} + 2, \omega_1 + 2)^2$.
-/
@[category research open, question, AMS 5]
theorem erdos_1172.part3 :
    GCH → OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2) := by
  sorry

/--
**Erdős–Rado theorem** [ER56] specialized under GCH:
$\omega_2 \to (\omega_1 + 1, \omega_1 + 1)^2$. Under GCH, $(2^{\aleph_0})^+ = \aleph_2$,
so the Erdős–Rado theorem at $\kappa = \aleph_0$ gives a monochromatic clique of order
type $\omega_1 + 1$ in any 2-coloring of $K_{\omega_2}$. The statements in Problem 1172
seek strictly larger homogeneous sets and represent open extensions of this theorem.
-/
@[category research solved, AMS 5]
theorem erdos_rado_binary_instance (hGCH : GCH) :
    OrdinalRamsey (ω_ 2) (ω_ 1 + 1) (ω_ 1 + 1) := by
  sorry

/-- `ω_ 1 < ω_ 2 < ω_ 3`. -/
@[category test, AMS 5]
example : ω_ 1 < ω_ 2 ∧ ω_ 2 < ω_ 3 := by
  exact ⟨Ordinal.omega_lt_omega.mpr one_lt_two,
         Ordinal.omega_lt_omega.mpr (by norm_num)⟩

/-- GCH implies CH. -/
@[category test, AMS 5]
example (h : GCH) : CH := h.toCH

/-- `ω_ 1 + 2 < ω_ 2` (since `ω_ 2` is principal under addition). -/
@[category test, AMS 5]
example : ω_ 1 + 2 < ω_ 2 := by
  apply isPrincipal_add_omega
  · exact Ordinal.omega_lt_omega.mpr one_lt_two
  · calc (2 : Ordinal) < ω := by exact_mod_cast Ordinal.natCast_lt_omega0 2
      _ ≤ ω_ 2 := omega0_le_omega 2

/-- The ordinal `ω_ 1 ^ (ω + 2)` from Part 3 is positive. -/
@[category test, AMS 5]
example : 0 < ω_ 1 ^ (ω + 2) := Ordinal.opow_pos _ (Ordinal.omega_pos 1)

end Erdos1172
