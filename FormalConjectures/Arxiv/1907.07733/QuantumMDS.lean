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
# The stabilizer quantum MDS conjecture

A quantum maximum distance separable (QMDS) code attains the quantum Singleton bound.
Huber and Grassl conjecture that a stabilizer QMDS code of distance at least three on
$q$-level systems has length at most $q^2+1$, except for one family in even characteristic.

In the additive model, each site carries a pair of elements of the field of order $q$.
The stabilizer labels form an additive subgroup orthogonal to itself for the trace-symplectic
pairing. They need not form a vector space over the full field.

*References:*
- F. Huber and M. Grassl, *Quantum Codes of Maximal Distance and Highly Entangled Subspaces*,
  [arXiv:1907.07733](https://arxiv.org/abs/1907.07733), Section 11, Conjecture 12, and Appendix C.
- A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli,
  [Nonbinary Stabilizer Codes over Finite Fields](https://arxiv.org/abs/quant-ph/0508070),
  Theorem 13 and Lemma 14.
-/

@[expose] public section

namespace Arxiv.«1907.07733».QuantumMDS

/-- The shift and phase labels of a Pauli error at each of $n$ sites. -/
abbrev PauliWord (F : Type*) (n : ℕ) := Fin n → F × F

variable {F : Type*} [Field F] {n : ℕ}

/-- The trace to the prime field of the symplectic pairing of two error labels. -/
noncomputable def traceSymplectic (p : ℕ) [Algebra (ZMod p) F] (x y : PauliWord F n) :
    ZMod p :=
  Algebra.trace (ZMod p) F (∑ i, ((x i).2 * (y i).1 - (x i).1 * (y i).2))

/-- Error labels commuting with every stabilizer label. -/
def symplecticDual (p : ℕ) [Algebra (ZMod p) F] (C : AddSubgroup (PauliWord F n)) :
    Set (PauliWord F n) :=
  {x | ∀ y ∈ C, traceSymplectic p x y = 0}

/-- For $k>0$ the distance is measured outside the stabilizer. For a self-dual code
($k=0$), every nonzero word of the dual contributes. -/
def distanceWords (p : ℕ) [Algebra (ZMod p) F] (C : AddSubgroup (PauliWord F n)) (k : ℕ) :
    Set (PauliWord F n) :=
  {x | x ∈ symplecticDual p C ∧ if k = 0 then x ≠ 0 else x ∉ C}

/-- The additive code for an $[[n,k,d]]_q$ stabilizer code attaining the Singleton bound.
The size identity is $|C|q^k=q^n$. Hamming weight counts nonzero pairs of labels. -/
def IsStabilizerQMDS (p : ℕ) [Algebra (ZMod p) F] [DecidableEq F]
    (C : AddSubgroup (PauliWord F n)) (k d : ℕ) : Prop :=
  n + 2 = k + 2 * d ∧
    Nat.card C * Nat.card F ^ k = Nat.card F ^ n ∧
    (∀ x ∈ C, x ∈ symplecticDual p C) ∧
    IsLeast {w : ℕ | ∃ x ∈ distanceWords p C k, hammingNorm x = w} d

/-- The conjectured length bound, including the exceptional family in even characteristic. -/
def WithinBound (q n k d : ℕ) : Prop :=
  n ≤ q ^ 2 + 1 ∨ (Even q ∧ n = q ^ 2 + 2 ∧ k + 4 = q ^ 2 ∧ d = 4)

@[category test, AMS 81 94]
theorem traceSymplectic_self (p : ℕ) [Algebra (ZMod p) F] (x : PauliWord F n) :
    traceSymplectic p x x = 0 := by
  simp [traceSymplectic, mul_comm]

@[category test, AMS 81 94]
theorem traceSymplectic_phase_shift :
    traceSymplectic 3 (fun _ : Fin 1 => ((0, 1) : ZMod 3 × ZMod 3)) (fun _ => (1, 0)) = 1 := by
  simp [traceSymplectic]

@[category test, AMS 81 94]
theorem one_qubit_weight :
    hammingNorm (fun _ : Fin 1 => ((1, 1) : ZMod 2 × ZMod 2)) = 1 := by
  decide

@[category test, AMS 81 94]
theorem distanceWords_bot (p : ℕ) [Algebra (ZMod p) F] (k : ℕ) :
    distanceWords p (⊥ : AddSubgroup (PauliWord F n)) k = {x | x ≠ 0} := by
  ext x
  simp [distanceWords, symplecticDual, traceSymplectic]

@[category test, AMS 81 94]
theorem distanceWords_selfDual (p : ℕ) [Algebra (ZMod p) F] (C : AddSubgroup (PauliWord F n))
    (h : symplecticDual p C = (C : Set (PauliWord F n))) :
    distanceWords p C 0 = {x | x ∈ C ∧ x ≠ 0} := by
  ext x
  simp [distanceWords, h]

@[category test, AMS 81 94]
theorem distanceWords_selfDual_succ (p : ℕ) [Algebra (ZMod p) F] (C : AddSubgroup (PauliWord F n))
    (h : symplecticDual p C = (C : Set (PauliWord F n))) (k : ℕ) :
    distanceWords p C (k + 1) = ∅ := by
  ext x
  simp [distanceWords, h]

/-- The trivial stabilizer on one qubit has parameters $[[1,1,1]]_2$. -/
@[category test, AMS 81 94]
theorem trivial_one_qubit_code :
    IsStabilizerQMDS 2 (⊥ : AddSubgroup (PauliWord (ZMod 2) 1)) 1 1 := by
  refine ⟨by decide, by simp, ?_, ?_⟩
  · simp [symplecticDual, traceSymplectic]
  · rw [distanceWords_bot]
    refine ⟨⟨fun _ => (1, 1), ?_, one_qubit_weight⟩, ?_⟩
    · exact hammingNorm_pos_iff.mp (by rw [one_qubit_weight]; decide)
    · rintro _ ⟨x, hx, rfl⟩
      exact hammingNorm_pos_iff.mpr hx

@[category test, AMS 81 94]
theorem five_qubit_bound : WithinBound 2 5 1 3 := by
  unfold WithinBound
  decide

@[category test, AMS 81 94]
theorem six_qubit_exception :
    6 + 2 = 0 + 2 * 4 ∧ ¬ 6 ≤ 2 ^ 2 + 1 ∧ WithinBound 2 6 0 4 := by
  unfold WithinBound
  decide

@[category test, AMS 81 94]
theorem distance_three_not_exception : ¬ WithinBound 2 6 2 3 := by
  unfold WithinBound
  decide

@[category test, AMS 81 94]
theorem odd_alphabet_not_exception : ¬ WithinBound 3 11 5 4 := by
  unfold WithinBound
  decide

/-- **Huber–Grassl, Conjecture 12.** For $d\ge 3$ a stabilizer QMDS code over the field of
order $q$ has $n\le q^2+1$, except for $[[q^2+2,q^2-4,4]]_q$ when $q$ is even. -/
@[category research open, AMS 81 94]
theorem quantum_mds (p : ℕ) [Finite F] [Algebra (ZMod p) F] [DecidableEq F]
    (C : AddSubgroup (PauliWord F n)) (k d : ℕ) :
    p.Prime → 3 ≤ d → IsStabilizerQMDS p C k d → WithinBound (Nat.card F) n k d := by
  sorry

/-- **Huber–Grassl, Conjecture 12 (`d = 3`).** Unconditional proof for arbitrary additive
stabilizer QMDS codes (`AddSubgroup (PauliWord F n)`, without assuming $\mathbb{F}_q$-linearity)
over every finite field of prime-power order $q = p^h$.

Archived Lean 4.37.0 formalization (with `0 sorry` and standard axioms only):
[doi:10.5281/zenodo.25888605](https://doi.org/10.5281/zenodo.25888605)
(`QuantumMDS_Part1.lean`, `quantum_mds_d3`). -/
@[category research solved, AMS 81 94]
theorem quantum_mds.variants.d3 (p : ℕ) [Finite F] [Algebra (ZMod p) F] [DecidableEq F]
    (C : AddSubgroup (PauliWord F n)) (k : ℕ) :
    p.Prime → IsStabilizerQMDS p C k 3 → WithinBound (Nat.card F) n k 3 := by
  sorry

/-- **Huber–Grassl, Conjecture 12 (`d = 4`).** Unconditional proof for arbitrary additive
stabilizer QMDS codes over every finite field of prime-power order $q = p^h$, establishing
$n \le q^2 + 1$ for odd $q$ and restricting even-$q$ codes with $n > q^2 + 1$ to the
exceptional family $[[q^2 + 2, q^2 - 4, 4]]_q$.

Archived Lean 4.37.0 formalization (with `0 sorry` and standard axioms only):
[doi:10.5281/zenodo.25888605](https://doi.org/10.5281/zenodo.25888605)
(`QuantumMDS_Final.lean`, `quantum_mds_d4`). -/
@[category research solved, AMS 81 94]
theorem quantum_mds.variants.d4 (p : ℕ) [Finite F] [Algebra (ZMod p) F] [DecidableEq F]
    (C : AddSubgroup (PauliWord F n)) (k : ℕ) :
    p.Prime → IsStabilizerQMDS p C k 4 → WithinBound (Nat.card F) n k 4 := by
  sorry

/-- **Huber–Grassl, Conjecture 12 (`d = 5`, even $q$).** Unconditional proof for arbitrary
additive stabilizer QMDS codes over every finite field of even order $q = 2^h$, via the
strengthened bound $n \le q^2 + d - 4$ for even $q$ and $d \ge 5$.

Archived Lean 4.37.0 formalization (with `0 sorry` and standard axioms only):
[doi:10.5281/zenodo.25888605](https://doi.org/10.5281/zenodo.25888605)
(`QuantumMDS_Final.lean`, `quantum_mds_d5_even`). -/
@[category research solved, AMS 81 94]
theorem quantum_mds.variants.d5_even (p : ℕ) [Finite F] [Algebra (ZMod p) F] [DecidableEq F]
    (C : AddSubgroup (PauliWord F n)) (k : ℕ) :
    p.Prime → Even (Nat.card F) → IsStabilizerQMDS p C k 5 →
      WithinBound (Nat.card F) n k 5 := by
  sorry

/-- **Huber–Grassl, Conjecture 12 (`q = 2`).** Unconditional proof for arbitrary additive
stabilizer qubit QMDS codes (`Nat.card F = 2`) for all distances $d \ge 3$.

Archived Lean 4.37.0 formalization (with `0 sorry` and standard axioms only):
[doi:10.5281/zenodo.25888605](https://doi.org/10.5281/zenodo.25888605)
(`QuantumMDS_Part1.lean`, `quantum_mds_q2`). -/
@[category research solved, AMS 81 94]
theorem quantum_mds.variants.q2 (p : ℕ) [Finite F] [Algebra (ZMod p) F] [DecidableEq F]
    (C : AddSubgroup (PauliWord F n)) (k d : ℕ) :
    p.Prime → Nat.card F = 2 → 3 ≤ d → IsStabilizerQMDS p C k d →
      WithinBound 2 n k d := by
  sorry

end Arxiv.«1907.07733».QuantumMDS
