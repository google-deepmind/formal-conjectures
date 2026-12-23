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
# Mansour's conjecture on Fourier concentration of DNF formulas

Mansour conjectured that the Fourier spectrum of a size-$t$ DNF is $\varepsilon$-concentrated on
$t^{O(\log(1/\varepsilon))}$ characters (the strong version of Mansour's conjecture; see
[O'D14, §4.1]). The best general bound remains Mansour's $t^{O(\log\log t)}$ dependence, and the
polynomial form of the conjecture is open.

We identify $\{-1, 1\}^n$ with $\mathbb{F}_2^n$, a bit $b \in \mathbb{F}_2$ standing for $(-1)^b$,
reusing the shared Boolean Fourier API in `BooleanFourier`.

*References:*
* [Man94] Y. Mansour, *Learning Boolean functions via the Fourier transform*, in
  *Theoretical Advances in Neural Computation and Learning*, Kluwer (1994), 391–424.
  [doi:10.1007/978-1-4615-2696-4_11](https://doi.org/10.1007/978-1-4615-2696-4_11)
* [O'D14] R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §4.1.
  [doi:10.1017/CBO9781139814782](https://doi.org/10.1017/CBO9781139814782)
* [LT21] V. Lecomte and L.-Y. Tan, *Sharper bounds on the Fourier concentration of DNFs*, 2021.
  [arXiv:2103.00051](https://arxiv.org/abs/2103.00051)
-/

@[expose] public section

open scoped BigOperators
open BooleanFourier

namespace MansourConjecture

variable {n : ℕ}

/-- A term is a conjunction of literals. It is satisfied when every literal matches. -/
def termSat (T : Finset (Fin n × ZMod 2)) (x : 𝔽₂ n) : Prop :=
  ∀ lit ∈ T, x lit.1 = lit.2

/-- A DNF is a disjunction of terms. -/
def dnfSat (D : Finset (Finset (Fin n × ZMod 2))) (x : 𝔽₂ n) : Prop :=
  ∃ T ∈ D, termSat T x

instance (T : Finset (Fin n × ZMod 2)) (x : 𝔽₂ n) : Decidable (termSat T x) :=
  inferInstanceAs (Decidable (∀ lit ∈ T, x lit.1 = lit.2))

instance (D : Finset (Finset (Fin n × ZMod 2))) (x : 𝔽₂ n) : Decidable (dnfSat D x) :=
  inferInstanceAs (Decidable (∃ T ∈ D, termSat T x))

/-- The $\{-1, 1\}$-valued evaluation of a DNF: `-1` when the formula is true. -/
def dnfEval (D : Finset (Finset (Fin n × ZMod 2))) (x : 𝔽₂ n) : ℝ :=
  if dnfSat D x then -1 else 1

/-- The spectrum of `f` is $\varepsilon$-concentrated on the family `F`. -/
noncomputable def IsFourierConcentrated (f : 𝔽₂ n → ℝ)
    (F : Finset (Finset (Fin n))) (ε : ℝ) : Prop :=
  ∑ S ∈ Finset.univ.filter (fun S => S ∉ F), fourierCoeff f S ^ 2 ≤ ε

/--
**Mansour's conjecture (strong form, [O'D14, §4.1]).**

There is a constant $C > 0$ such that every DNF of size $t \ge 2$ is $\varepsilon$-concentrated on
at most $t^{C \log(1/\varepsilon)}$ Fourier characters, for every $\varepsilon \in (0, 1/2]$.
-/
@[category research open, AMS 5 68]
theorem mansour_conjecture :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (D : Finset (Finset (Fin n × ZMod 2))),
        2 ≤ D.card →
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
            ∃ F : Finset (Finset (Fin n)),
              (F.card : ℝ) ≤ Real.rpow (D.card : ℝ) (C * Real.log (1 / ε)) ∧
                IsFourierConcentrated (dnfEval D) F ε := by
  sorry

/-- Every DNF evaluation squares to $1$. -/
@[category test, AMS 68]
theorem dnfEval_sq (D : Finset (Finset (Fin n × ZMod 2))) (x : 𝔽₂ n) :
    dnfEval D x ^ 2 = 1 := by
  unfold dnfEval
  split_ifs <;> norm_num

/-- The empty DNF is the constant function $1$. -/
@[category test, AMS 68]
lemma dnfEval_empty (x : 𝔽₂ n) : dnfEval (∅ : Finset (Finset (Fin n × ZMod 2))) x = 1 := by
  simp [dnfEval, dnfSat]

/-- The constant DNF has Fourier coefficient $1$ at the empty character and $0$ elsewhere. -/
@[category test, AMS 68]
theorem fourierCoeff_empty_dnf (S : Finset (Fin n)) :
    fourierCoeff (dnfEval (∅ : Finset (Finset (Fin n × ZMod 2)))) S =
      if S = ∅ then 1 else 0 := by
  have h : dnfEval (∅ : Finset (Finset (Fin n × ZMod 2))) = fun _ : 𝔽₂ n => (1 : ℝ) :=
    funext dnfEval_empty
  rw [h, fourierCoeff_const_one]

/-- Parseval's identity for a DNF: the squared Fourier coefficients sum to $1$. -/
@[category test, AMS 68]
theorem parseval_boolean (D : Finset (Finset (Fin n × ZMod 2))) :
    ∑ S : Finset (Fin n), fourierCoeff (dnfEval D) S ^ 2 = 1 :=
  parseval_of_sq_eq_one (dnfEval_sq D)

end MansourConjecture
