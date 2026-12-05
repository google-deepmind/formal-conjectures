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
# Mathoverflow 180069

Let $p$ be a prime, let $d \ge 0$ be an integer, and let
$\Lambda_d = \mathbb{Z}_p[[T_1, \dots, T_d]]$ be the $d$-variable formal power series ring over the
$p$-adic integers. Let $g \in \Lambda_d$ be irreducible, let $n \ge 1$, put $E = \Lambda_d / (g^n)$,
and let $A = C / (g^n) \trianglelefteq E$ be the image of an ideal $C \trianglelefteq \Lambda_d$
containing $g^n$ as well as two coprime elements of $\Lambda_d$. Given monic polynomials
$f_1, \dots, f_d \in \mathbb{Z}_p[X]$, set $I = (f_1(T_1), \dots, f_d(T_d)) E$. Is $E / I$ finite if
and only if $A / I A$ is finite, and when finite must $|A / I A| \ge |E / I|$ hold?

Posed on September 4, 2014 (unedited, with no comments). The answer is **yes** in full generality,
and in fact $|E / I|$ divides $|A / I A|$ whenever $E / I$ is finite (via a Weierstrass finite-free
base change over $S_d = \mathbb{Z}_p[[Y_1, \dots, Y_d]]$, adjugate determinant-trick faithfulness,
height-one DVR zeroth Fitting ideal divisibility, and Smith normal form over $\mathbb{Z}_p$).

*Reference:* [mathoverflow/180069](https://mathoverflow.net/questions/180069) asked by
[*user447241*](https://mathoverflow.net/users/57823/user447241)
-/

@[expose] public section

namespace Mathoverflow180069

/-- The $d$-variable formal power series ring over the $p$-adic integers. -/
abbrev Series (p d : ℕ) [Fact p.Prime] := MvPowerSeries (Fin d) (PadicInt p)

set_option linter.style.formal_proof_palomar false in
/--
For every prime `p`, `d : ℕ`, irreducible `g ∈ ℤ_p⟦T_1, …, T_d⟧`, `n > 0`, ideal `C` containing
`g ^ n` and two coprime elements, and monic polynomials `f_1, …, f_d ∈ ℤ_p[X]`, with
`E = ℤ_p⟦T_1, …, T_d⟧ / (g ^ n)`, `A = C / (g ^ n)`, and `I = (f_1(T_1), …, f_d(T_d)) E`, the
quotient `E / I` is finite if and only if `A / I A` is finite, and when finite
`Nat.card (E / I) ≤ Nat.card (A / I A)`, answering
[mathoverflow/180069](https://mathoverflow.net/questions/180069) in the affirmative.
-/
@[category research solved, question, AMS 11 13, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-180069/blob/652a2169e4abfade6d49bede95f21bd06fe8f2d6/Mathoverflow180069.lean#L90"]
theorem mathoverflow_180069
    (p d : ℕ) [Fact p.Prime] (g : Series p d) (hg : Irreducible g)
    (n : ℕ) (hn : 0 < n) (C : Ideal (Series p d)) (hpow : g ^ n ∈ C)
    (hcop : ∃ a ∈ C, ∃ b ∈ C, IsRelPrime a b)
    (f : Fin d → Polynomial (PadicInt p)) (hmonic : ∀ i, (f i).Monic) :
    let K : Ideal (Series p d) := Ideal.span {g ^ n}
    let E := Series p d ⧸ K
    let π := Ideal.Quotient.mk K
    let A : Ideal E := C.map π
    let I : Ideal E := Ideal.span (Set.range fun i : Fin d =>
      π ((f i).eval₂ MvPowerSeries.C (MvPowerSeries.X i)))
    let QA := A ⧸ (I • (⊤ : Submodule E A))
    (Finite (E ⧸ I) ↔ Finite QA) ∧ (Finite (E ⧸ I) → Nat.card (E ⧸ I) ≤ Nat.card QA) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Exact divisibility strengthening of
[mathoverflow/180069](https://mathoverflow.net/questions/180069): under the same hypotheses, `E / I`
is finite if and only if `A / I A` is finite, and when finite `Nat.card (E / I)` divides
`Nat.card (A / I A)`.
-/
@[category research solved, AMS 11 13, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-180069/blob/652a2169e4abfade6d49bede95f21bd06fe8f2d6/Mathoverflow180069.lean#L109"]
theorem mathoverflow_180069.variants.dvd
    (p d : ℕ) [Fact p.Prime] (g : Series p d) (hg : Irreducible g)
    (n : ℕ) (hn : 0 < n) (C : Ideal (Series p d)) (hpow : g ^ n ∈ C)
    (hcop : ∃ a ∈ C, ∃ b ∈ C, IsRelPrime a b)
    (f : Fin d → Polynomial (PadicInt p)) (hmonic : ∀ i, (f i).Monic) :
    let K : Ideal (Series p d) := Ideal.span {g ^ n}
    let E := Series p d ⧸ K
    let π := Ideal.Quotient.mk K
    let A : Ideal E := C.map π
    let I : Ideal E := Ideal.span (Set.range fun i : Fin d =>
      π ((f i).eval₂ MvPowerSeries.C (MvPowerSeries.X i)))
    let QA := A ⧸ (I • (⊤ : Submodule E A))
    (Finite (E ⧸ I) ↔ Finite QA) ∧ (Finite (E ⧸ I) → Nat.card (E ⧸ I) ∣ Nat.card QA) := by
  sorry

end Mathoverflow180069
