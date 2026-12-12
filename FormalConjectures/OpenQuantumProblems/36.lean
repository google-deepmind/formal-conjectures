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

A *joint measurement framework* has finitely many experiments $x = 1, \dots, m$, experiment $x$
having a finite set of outcomes $A_x$; a *history* is a choice of outcome for every experiment,
$\Omega = A_1 \times \dots \times A_m$. A *decoherence functional* is a matrix $D$ on
$\mathbb{C}^\Omega$ that is Hermitian, weakly positive ($\langle A|D|A\rangle \ge 0$ for every
event $A \subseteq \Omega$, where $|A\rangle = \sum_{a \in A} |a\rangle$), normalised
($\langle \Omega|D|\Omega\rangle = 1$) and decoheres on the partition of $\Omega$ by the outcome
of each experiment $x$: $\langle A_{x,a}|D|A_{x,a'}\rangle = 0$ for $a \ne a'$, where $A_{x,a}$
is the event that experiment $x$ gives $a$. The problem page requires decoherence on every
partition of $\Omega$ that a feasible experiment can determine. Only the partitions by a single
experiment's outcome are required here. This admits more candidates $D$, so the negative answer
below is stronger. Independent systems compose by the tensor product $D_1 \otimes D_2$. Weak
positivity is not preserved by tensor products, while strong positivity ($D \ge 0$) is.

**Problem:** Find a joint measurement framework and a decoherence functional $D$ with
$D \not\ge 0$ such that $D^{\otimes n}$ is weakly positive for every $n$.

The problem page states this equivalently as: find a set of decoherence functionals, closed under
tensor products, that contains an element that is not strongly positive. Only the tensor-power
form is stated here.

**Answer: there is none.** By the contrapositive of Dowker and Wilkes (2022, Lemma 12), read in
matrix form for a finite system, if every tensor power of a normalised Hermitian matrix $D$ is
weakly positive, then $D$ is positive semidefinite or all its entries are real and non-negative.
Boës and Navascués (2017, end of Section III) observe that a decoherence functional with real
non-negative entries is diagonal, because it decoheres on the partition by each experiment's
outcome, so it is positive semidefinite. Together these give `oqp_36`. Neither paper states this
answer to the problem, and the Open Quantum Problems site still lists Problem 36 as open; the
combination is proved in Lean in the Palomar entry cited in the `formal_proof` attributes below.

The same holds under the weak decoherence axiom of quantum measure theory, as Boës and Navascués
state it (Section II, eq. (1)), where only the real part of each cross term has to vanish
(`oqp_36.variants.weak_decoherence`). Boës and Navascués themselves adopt the strong form.
"Every $n$" matters: a decoherence functional can compose with finitely many copies of itself
without being strongly positive (Boës and Navascués, Lemma 2).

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

/-- $\langle A|D|A\rangle$ for the event $A$, with $|A\rangle = \sum_{a \in A} |a\rangle$: the
sum of the entries of $D$ over $A \times A$. -/
def eventValue {Ω : Type*} (D : Matrix Ω Ω ℂ) (A : Finset Ω) : ℂ :=
  ∑ a ∈ A, ∑ b ∈ A, D a b

/-- Weak positivity: $\langle A|D|A\rangle \ge 0$ for every finite event $A$. -/
def WeaklyPositive {Ω : Type*} (D : Matrix Ω Ω ℂ) : Prop :=
  ∀ A : Finset Ω, 0 ≤ eventValue D A

/-- The tensor power $D^{\otimes n}$: the $n$-fold Kronecker power of $D$, on the histories
`Fin n → Ω` of $n$ independent copies, $D^{\otimes n}(u, v) = \prod_i D(u_i, v_i)$. -/
def tensorPow {Ω : Type*} (D : Matrix Ω Ω ℂ) (n : ℕ) : Matrix (Fin n → Ω) (Fin n → Ω) ℂ :=
  fun u v => ∏ i, D (u i) (v i)

/-- A decoherence functional on a joint measurement framework, with the axioms of Open Quantum
Problem 36: Hermiticity, weak positivity, normalisation, and decoherence, required here only on
the partition of the histories by the outcome of each experiment $x$ (for $a \ne a'$,
$\langle A_{x,a}|D|A_{x,a'}\rangle = 0$, where $A_{x,a}$ is the event that experiment $x$
gives $a$). -/
structure IsDecoherenceFunctional {m : ℕ} {d : Fin m → ℕ}
    (D : Matrix (History m d) (History m d) ℂ) : Prop where
  isHermitian : D.IsHermitian
  weaklyPositive : WeaklyPositive D
  normalised : eventValue D Finset.univ = 1
  decoheres : ∀ (x : Fin m) (a a' : Fin (d x)), a ≠ a' →
    ∑ ω ∈ Finset.univ.filter (fun ω : History m d => ω x = a),
      ∑ ω' ∈ Finset.univ.filter (fun ω' : History m d => ω' x = a'), D ω ω' = 0

/-- A decoherence functional with *weak* decoherence, the decoherence axiom of quantum measure
theory as Boës and Navascués state it (Section II, eq. (1)): as `IsDecoherenceFunctional`, but
only the real part of each cross term $\langle A_{x,a}|D|A_{x,a'}\rangle$, $a \ne a'$, has to
vanish. -/
structure IsWeakDecoherenceFunctional {m : ℕ} {d : Fin m → ℕ}
    (D : Matrix (History m d) (History m d) ℂ) : Prop where
  isHermitian : D.IsHermitian
  weaklyPositive : WeaklyPositive D
  normalised : eventValue D Finset.univ = 1
  decoheres_re : ∀ (x : Fin m) (a a' : Fin (d x)), a ≠ a' →
    (∑ ω ∈ Finset.univ.filter (fun ω : History m d => ω x = a),
      ∑ ω' ∈ Finset.univ.filter (fun ω' : History m d => ω' x = a'), D ω ω').re = 0

/-- Every decoherence functional satisfies the weak decoherence axiom. -/
@[category API, AMS 15 81]
theorem IsDecoherenceFunctional.toWeak {m : ℕ} {d : Fin m → ℕ}
    {D : Matrix (History m d) (History m d) ℂ} (hD : IsDecoherenceFunctional D) :
    IsWeakDecoherenceFunctional D :=
  ⟨hD.isHermitian, hD.weaklyPositive, hD.normalised,
    fun x a a' h => by rw [hD.decoheres x a a' h, Complex.zero_re]⟩

/-- **Open Quantum Problem 36.** Is there a joint measurement framework and a decoherence
functional $D$ on it such that $D$ is not strongly positive ($D \not\ge 0$) while $D^{\otimes n}$
is weakly positive for every $n$? No (Dowker and Wilkes 2022, Lemma 12, with Boës and Navascués
2017, Section III). -/
@[category research solved, question, AMS 15 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000053"]
theorem oqp_36 : ¬ ∃ (m : ℕ) (d : Fin m → ℕ) (D : Matrix (History m d) (History m d) ℂ),
    IsDecoherenceFunctional D ∧ ¬ D.PosSemidef ∧ ∀ n, WeaklyPositive (tensorPow D n) := by
  sorry

/-- The same negative answer under the weak decoherence axiom of quantum measure theory, where
only the real part of each cross term $\langle A_{x,a}|D|A_{x,a'}\rangle$ has to vanish. -/
@[category research solved, AMS 15 81, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000053"]
theorem oqp_36.variants.weak_decoherence :
    ¬ ∃ (m : ℕ) (d : Fin m → ℕ) (D : Matrix (History m d) (History m d) ℂ),
      IsWeakDecoherenceFunctional D ∧ ¬ D.PosSemidef ∧ ∀ n, WeaklyPositive (tensorPow D n) := by
  sorry

section Tests

/-- The first tensor power is $D$ itself, read on one copy. -/
@[category test, AMS 15 81]
theorem tensorPow_one_apply {Ω : Type*} (D : Matrix Ω Ω ℂ) (u v : Fin 1 → Ω) :
    tensorPow D 1 u v = D (u 0) (v 0) := by
  simp [tensorPow]

/-- The empty event has value zero. -/
@[category test, AMS 15 81]
theorem eventValue_empty {Ω : Type*} (D : Matrix Ω Ω ℂ) : eventValue D ∅ = 0 := by
  simp [eventValue]

/-! ### The first two conditions of `oqp_36` can hold together

On two experiments with two outcomes each, with histories $u_0 u_1 = 00, 01, 10, 11$ in this
order, the matrix
$\frac{1}{16}\begin{pmatrix} 1 & 0 & 2 & 0 \\ 0 & 7 & 0 & -2 \\ 2 & 0 & 1 & 0 \\
0 & -2 & 0 & 7 \end{pmatrix}$ is a decoherence functional that is not positive semidefinite.
So `oqp_36` is not vacuous; by `oqp_36`, some tensor power of this matrix is not weakly
positive. -/

/-- The histories of two experiments with two outcomes each. -/
abbrev Hist2 := History 2 (fun _ => 2)

/-- $16 D$ for the example, as an integer matrix. For histories $u = (u_0, u_1)$: the diagonal
entry is $1$ when $u_1 = 0$ and $7$ when $u_1 = 1$; histories with the same $u_1$ and different
$u_0$ couple with $2$ when $u_1 = 0$ and $-2$ when $u_1 = 1$; all other entries are $0$. -/
def exampleInt (u v : Hist2) : ℤ :=
  if u = v then (if u 1 = 0 then 1 else 7)
  else if u 1 = v 1 then (if u 1 = 0 then 2 else -2) else 0

/-- The example decoherence functional, `exampleInt / 16`. -/
noncomputable def exampleDF : Matrix Hist2 Hist2 ℂ := fun u v => (exampleInt u v : ℂ) / 16

/-- An integer over $16$ is non-negative in `ComplexOrder` exactly when the integer is. -/
@[category test, AMS 15 81]
theorem intCast_div_sixteen_nonneg_iff (k : ℤ) : 0 ≤ (k : ℂ) / 16 ↔ 0 ≤ k := by
  have h : (k : ℂ) / 16 = (((k : ℝ) / 16 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.zero_le_real, le_div_iff₀ (by norm_num), zero_mul]
  exact_mod_cast Iff.rfl

/-- An event's value for the example is the integer event value over $16$. -/
@[category test, AMS 15 81]
theorem eventValue_exampleDF (A : Finset Hist2) :
    eventValue exampleDF A = ((∑ a ∈ A, ∑ b ∈ A, exampleInt a b : ℤ) : ℂ) / 16 := by
  simp only [eventValue, exampleDF, Int.cast_sum, Finset.sum_div]

/-- The example is symmetric. -/
@[category test, AMS 15 81]
theorem exampleInt_symm : ∀ u v, exampleInt u v = exampleInt v u := by decide

/-- Every event has a non-negative value. -/
@[category test, AMS 15 81]
theorem exampleInt_weaklyPositive :
    ∀ A : Finset Hist2, 0 ≤ ∑ a ∈ A, ∑ b ∈ A, exampleInt a b := by decide

/-- The entries sum to $16$. -/
@[category test, AMS 15 81]
theorem exampleInt_total : ∑ a, ∑ b, exampleInt a b = 16 := by decide

/-- The cross terms of both experiments vanish. -/
@[category test, AMS 15 81]
theorem exampleInt_decoheres : ∀ (x : Fin 2) (a a' : Fin 2), a ≠ a' →
    ∑ ω ∈ Finset.univ.filter (fun ω : Hist2 => ω x = a),
      ∑ ω' ∈ Finset.univ.filter (fun ω' : Hist2 => ω' x = a'), exampleInt ω ω' = 0 := by
  decide

/-- The vector $e_{00} - e_{10}$. -/
def exampleVec (u : Hist2) : ℤ := if u 1 = 0 then (if u 0 = 0 then 1 else -1) else 0

/-- The quadratic form at `exampleVec` is $-2$. -/
@[category test, AMS 15 81]
theorem exampleInt_quadratic :
    ∑ u, ∑ v, exampleVec u * exampleInt u v * exampleVec v = -2 := by decide

/-- The example is a decoherence functional. -/
@[category test, AMS 15 81]
theorem exampleDF_isDecoherenceFunctional : IsDecoherenceFunctional exampleDF where
  isHermitian := by
    ext u v
    simp only [conjTranspose_apply, exampleDF, star_div₀, star_intCast, star_ofNat,
      exampleInt_symm]
  weaklyPositive A := by
    rw [eventValue_exampleDF, intCast_div_sixteen_nonneg_iff]
    exact exampleInt_weaklyPositive A
  normalised := by
    rw [eventValue_exampleDF, exampleInt_total]
    norm_num
  decoheres x a a' h := by
    have hz := exampleInt_decoheres x a a' h
    simp only [exampleDF, ← Finset.sum_div]
    rw [div_eq_zero_iff]
    left
    exact_mod_cast hz

/-- The example is not positive semidefinite: its quadratic form at $e_{00} - e_{10}$ is
$-2/16$. -/
@[category test, AMS 15 81]
theorem exampleDF_not_posSemidef : ¬ exampleDF.PosSemidef := by
  intro h
  have hq := h.dotProduct_mulVec_nonneg (fun u => (exampleVec u : ℂ))
  have key : star (fun u => (exampleVec u : ℂ)) ⬝ᵥ (exampleDF *ᵥ fun u => (exampleVec u : ℂ))
      = ((∑ u, ∑ v, exampleVec u * exampleInt u v * exampleVec v : ℤ) : ℂ) / 16 := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_intCast, exampleDF, Int.cast_sum,
      Int.cast_mul, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [key, intCast_div_sixteen_nonneg_iff, exampleInt_quadratic] at hq
  norm_num at hq

/-- The hypotheses `IsDecoherenceFunctional D` and `¬ D.PosSemidef` of `oqp_36` can hold
together. -/
@[category test, AMS 15 81]
theorem exists_decoherenceFunctional_not_posSemidef :
    ∃ (m : ℕ) (d : Fin m → ℕ) (D : Matrix (History m d) (History m d) ℂ),
      IsDecoherenceFunctional D ∧ ¬ D.PosSemidef :=
  ⟨2, fun _ => 2, exampleDF, exampleDF_isDecoherenceFunctional, exampleDF_not_posSemidef⟩

end Tests

end OpenQuantumProblem36
