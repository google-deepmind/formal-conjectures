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
# Open Quantum Problem 36: Composition of decoherence functionals

A *joint measurement framework* has experiments $x = 1, \dots, m$, experiment $x$ having
outcomes $A_x$; a *history* is a choice of outcome for every experiment,
$\Omega = A_1 \times \dots \times A_m$. A *decoherence functional* is a matrix $D$ on
$\mathbb{C}^\Omega$ that is Hermitian, weakly positive ($\langle A|D|A\rangle \ge 0$ for every
event $A \subseteq \Omega$, where $|A\rangle = \sum_{a \in A} |a\rangle$), normalised
($\langle \Omega|D|\Omega\rangle = 1$) and decoheres on the partition of $\Omega$ by the outcome
of each experiment $x$: $\langle A_{x,a}|D|A_{x,a'}\rangle = 0$ for $a \ne a'$. Independent
systems compose by the tensor product $D_1 \otimes D_2$. Weak positivity is not preserved by
tensor products, while strong positivity ($D \ge 0$) is.

**Problem:** Find a joint measurement framework and a decoherence functional $D$ with
$D \not\ge 0$ such that $D^{\otimes n}$ is weakly positive for every $n$.

The problem page also asks for a set of decoherence functionals, closed under tensor products,
that contains an element that is not strongly positive. Only the first form is stated here.

**Answer: there is none.** Dowker and Wilkes (2022, Lemma 12) prove that if every tensor power
of a Hermitian matrix $D$ is weakly positive, then $D$ is positive semidefinite or all its
entries are real and non-negative. Boës and Navascués (2017, Section III) observe that a
decoherence functional with real non-negative entries is diagonal, because it decoheres on the
partition by each experiment's outcome, so it is positive semidefinite. Together these give
`oqp_36`. The same holds under Boës and Navascués' weaker decoherence axiom, where only the real
part of each cross term vanishes (`oqp_36.variants.weak_decoherence`). "Every $n$" matters: a
decoherence functional can compose with finitely many copies of itself without being strongly
positive (Boës and Navascués, Lemma 2).

*References:*
- Open Quantum Problems, Problem 36:
  <https://oqp.iqoqi.oeaw.ac.at/composition-of-decoherence-functionals>
- Formal Conjectures issue #3453:
  <https://github.com/google-deepmind/formal-conjectures/issues/3453>
- P. Boës and M. Navascués,
  *Composing decoherence functionals*,
  Phys. Rev. A 95, 022114 (2017),
  [arXiv:1609.09723](https://arxiv.org/abs/1609.09723).
- F. Dowker and H. Wilkes,
  *An argument for strong positivity of the decoherence functional in the path integral
  approach to the foundations of quantum theory*,
  AVS Quantum Science 4, 012601 (2022),
  [arXiv:2011.06120](https://arxiv.org/abs/2011.06120).
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace OpenQuantumProblem36

/-- The histories of a joint measurement framework with experiments `x : Fin m`, experiment `x`
having outcomes `Fin (d x)`: a history assigns an outcome to every experiment. -/
abbrev History (m : ℕ) (d : Fin m → ℕ) : Type := (x : Fin m) → Fin (d x)

/-- `⟨A|D|A⟩` for the event `A`, with `|A⟩ = ∑_{a ∈ A} |a⟩`: the sum of the entries of `D` over
`A × A`. -/
def eventValue {Ω : Type*} (D : Matrix Ω Ω ℂ) (A : Finset Ω) : ℂ :=
  ∑ a ∈ A, ∑ b ∈ A, D a b

/-- Weak positivity: `⟨A|D|A⟩ ≥ 0` for every finite event `A`. -/
def WeaklyPositive {Ω : Type*} (D : Matrix Ω Ω ℂ) : Prop :=
  ∀ A : Finset Ω, 0 ≤ eventValue D A

/-- The tensor power `D^{⊗n}`: the `n`-fold Kronecker power of `D`, on the histories
`Fin n → Ω` of `n` independent copies, `D^{⊗n}(u, v) = ∏ᵢ D(uᵢ, vᵢ)`. -/
def tensorPow {Ω : Type*} (D : Matrix Ω Ω ℂ) (n : ℕ) : Matrix (Fin n → Ω) (Fin n → Ω) ℂ :=
  fun u v => ∏ i, D (u i) (v i)

/-- A decoherence functional on a joint measurement framework, with the axioms of Open Quantum
Problem 36: Hermiticity, weak positivity, normalisation, and decoherence on the partition of the
histories by the outcome of each experiment `x` (for `a ≠ a'`, `⟨A_{x,a}|D|A_{x,a'}⟩ = 0`, where
`A_{x,a}` is the event that experiment `x` gives `a`). -/
structure IsDecoherenceFunctional {m : ℕ} {d : Fin m → ℕ}
    (D : Matrix (History m d) (History m d) ℂ) : Prop where
  isHermitian : D.IsHermitian
  weaklyPositive : WeaklyPositive D
  normalised : eventValue D Finset.univ = 1
  decoheres : ∀ (x : Fin m) (a a' : Fin (d x)), a ≠ a' →
    ∑ ω ∈ Finset.univ.filter (fun ω : History m d => ω x = a),
      ∑ ω' ∈ Finset.univ.filter (fun ω' : History m d => ω' x = a'), D ω ω' = 0

/-- A decoherence functional with *weak* decoherence, the decoherence axiom of Boës and Navascués
(Section II, axiom 5): as `IsDecoherenceFunctional`, but only the real part of each cross term
`⟨A_{x,a}|D|A_{x,a'}⟩`, `a ≠ a'`, has to vanish. -/
structure IsWeakDecoherenceFunctional {m : ℕ} {d : Fin m → ℕ}
    (D : Matrix (History m d) (History m d) ℂ) : Prop where
  isHermitian : D.IsHermitian
  weaklyPositive : WeaklyPositive D
  normalised : eventValue D Finset.univ = 1
  decoheres_re : ∀ (x : Fin m) (a a' : Fin (d x)), a ≠ a' →
    (∑ ω ∈ Finset.univ.filter (fun ω : History m d => ω x = a),
      ∑ ω' ∈ Finset.univ.filter (fun ω' : History m d => ω' x = a'), D ω ω').re = 0

/-- **Open Quantum Problem 36.** Is there a joint measurement framework and a decoherence
functional `D` on it such that `D` is not strongly positive (`D ≱ 0`) while `D^{⊗n}` is weakly
positive for every `n`? No (Dowker and Wilkes 2022, Lemma 12, with Boës and Navascués 2017,
Section III). -/
@[category research solved, question, AMS 15 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000053"]
theorem oqp_36 : ¬ ∃ (m : ℕ) (d : Fin m → ℕ) (D : Matrix (History m d) (History m d) ℂ),
    IsDecoherenceFunctional D ∧ ¬ D.PosSemidef ∧ ∀ n, WeaklyPositive (tensorPow D n) := by
  sorry

/-- The same negative answer under Boës and Navascués' own, weaker decoherence axiom, where only
the real part of each cross term `⟨A_{x,a}|D|A_{x,a'}⟩` has to vanish. -/
@[category research solved, question, AMS 15 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000053"]
theorem oqp_36.variants.weak_decoherence :
    ¬ ∃ (m : ℕ) (d : Fin m → ℕ) (D : Matrix (History m d) (History m d) ℂ),
      IsWeakDecoherenceFunctional D ∧ ¬ D.PosSemidef ∧ ∀ n, WeaklyPositive (tensorPow D n) := by
  sorry

section Tests

/-- Every decoherence functional satisfies the weak decoherence axiom. -/
@[category API, AMS 15 81]
theorem IsDecoherenceFunctional.toWeak {m : ℕ} {d : Fin m → ℕ}
    {D : Matrix (History m d) (History m d) ℂ} (hD : IsDecoherenceFunctional D) :
    IsWeakDecoherenceFunctional D :=
  ⟨hD.isHermitian, hD.weaklyPositive, hD.normalised,
    fun x a a' h => by rw [hD.decoheres x a a' h, Complex.zero_re]⟩

/-- The first tensor power is `D` itself, read on one copy. -/
@[category test, AMS 15 81]
theorem tensorPow_one_apply {Ω : Type*} (D : Matrix Ω Ω ℂ) (u v : Fin 1 → Ω) :
    tensorPow D 1 u v = D (u 0) (v 0) := by
  simp [tensorPow]

/-- The empty event has value zero. -/
@[category test, AMS 15 81]
theorem eventValue_empty {Ω : Type*} (D : Matrix Ω Ω ℂ) : eventValue D ∅ = 0 := by
  simp [eventValue]

end Tests

end OpenQuantumProblem36
