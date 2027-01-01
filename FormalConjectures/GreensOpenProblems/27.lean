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
# Green's Open Problem 27

References:
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.27)
- [Be23] Bedert, Benjamin. "On unique sums in Abelian groups." Combinatorica 44.2 (2024): 269-298.
- [CY26] Cao, Jiao-Long, and Ye Yuan. "A Second-Logarithm Lower Bound for Sets with No Unique
  Sums." arXiv preprint arXiv:2608.06728 (2026).
- [He26] He, Xinjie. "A near-quadratic lower bound for sets with no unique sums." Working draft
  (July 21, 2026):
  https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUS_edited.tex.
  Its Lean 4 proof is registered as
  [PALOMAR-2026-08-18-000003](https://palomar-registry.org/entry.html?id=PALOMAR-2026-08-18-000003&version=1).
- [HY26] Hou, Jianfeng, and Kai Yang. "A near-quadratic lower bound for sets with no unique sums."
  arXiv:2610.09349v1 (2026), withdrawn.
- [Li26] Li, Zecheng. "The minimum size of sets with no unique sums." Preprint (2026).
  [DOI](https://doi.org/10.5281/zenodo.25440649).
- [Wa26] Watson, Mark. "The minimum size of a set with no unique sums." Preprint (2026).
  [DOI](https://doi.org/10.5281/zenodo.25604343).
- [St76] Straus, E. G. "Differences of residues (mod p)." Journal of Number Theory 8.1 (1976): 40-42.
- [A398173] [OEIS A398173](https://oeis.org/A398173), the values of $m(p)$ for the first primes.
-/

@[expose] public section

open Asymptotics Filter

namespace Green27

/--
This is $m(p)$ in [Be23]: the size of the smallest set $A \subset \mathbb{Z} / p\mathbb{Z}$ (with
at least two elements) for which no element in the sumset $A + A$ has a unique representation.
-/
noncomputable def m (p : ℕ) : ℝ :=
  (sInf { (A.card) | (A : Finset (ZMod p)) (_ : 2 ≤ A.card) (_ : HasNoUniqueRepresentation A) } : ℝ)

/-- `atTop` restricted to prime numbers. -/
def primesAtTop : Filter ℕ := atTop ⊓ 𝓟 {p : ℕ | p.Prime}

/-- Bedert's lower bound [Be23, Theorem 3]. This was the best known bound when Green's list was
written; it has since been improved, see `green_27.lower`. -/
noncomputable def lowerBest (p : ℕ) : ℝ :=
  (Real.sqrt (Real.log (Real.log (Real.log (p : ℝ)))) /
   Real.log (Real.log (Real.log (Real.log (p : ℝ))))) * Real.log (p : ℝ)

/-- Bedert's upper bound [Be23, Theorem 5], sharp up to a constant factor [Li26, Theorem 1.1]. -/
noncomputable def upperBest (p : ℕ) : ℝ := (Real.log (p : ℝ)) ^ 2

noncomputable def green_27.equivalent.answer : ℕ → ℝ :=
  fun p ↦ (1 / 2) * (Real.log p / Real.log 3) ^ 2

/--
What is the size of the smallest set $A \subset \mathbb{Z} / p\mathbb{Z}$ (with at least two elements)
for which no element in the sumset $A + A$ has a unique representation?

Watson [Wa26, Theorem 1] proves $m(p) \sim \tfrac12(\log_3 p)^2$ along the primes.
Cao and Yuan [CY26, Theorem 1.3] obtained the upper bound with this leading constant.
-/
@[category research solved, question value, AMS 5 11]
theorem green_27.equivalent :
  green_27.equivalent.answer ~[primesAtTop] m := by
  sorry

noncomputable def green_27.lower.answer : ℕ → ℝ := fun p ↦ Real.log p * Real.log (Real.log p)

/-- Propose a better lower bound along primes.

Cao and Yuan [CY26, Theorem 1.1] prove $m(p) \gg \log p \log \log p$. This beats `lowerBest`,
since $\sqrt{\log \log \log p} / \log \log \log \log p = o(\log \log p)$.

Xinjie He [He26, Theorem 1.2] and Hou and Yang [HY26, Theorem 1.1] prove the stronger bound
$m(p) \gg (\log p / \log \log p)^2$. He's proof is formalised in Lean, see
`green_27.variants.lower_he26_hy26`. Together with `green_27.variants.upper_be23`, this lower bound
gives $m(p) = (\log p)^{2 + o(1)}$. See `green_27.equivalent` for the asymptotic formula. -/
@[category research solved, question value, AMS 5 11]
theorem green_27.lower :
    (lowerBest =o[primesAtTop] green_27.lower.answer) ∧ (green_27.lower.answer =O[primesAtTop] m)
      := by
  sorry

/-- Can one improve on Bedert's upper bound by a factor tending to infinity along the primes?

No. Li [Li26, Theorem 1.1] proves $m(p) \asymp (\log p)^2$. -/
@[category research solved, question, AMS 5 11]
theorem green_27.upper :
    ¬ ∃ f : ℕ → ℝ, (f =o[primesAtTop] upperBest) ∧ (m =O[primesAtTop] f) := by
  sorry

/--
We have $m(p) \geq \omega(p) \log p$ for some function $\omega(p)$ tending to infinity [Be23, Theorem 3].
-/
@[category research solved, AMS 5 11]
theorem green_27.variants.lower_be23 :
  ∃ ω : ℕ → ℝ, Tendsto ω primesAtTop atTop ∧
    ∀ᶠ p in primesAtTop,
      ω p * Real.log (p : ℝ) ≤ m p := by
  sorry
  
/-- Lower bound: $\log p \log \log p \ll m(p)$ [CY26, Theorem 1.1]. -/
@[category research solved, AMS 5 11]
theorem green_27.variants.lower_cy26 :
  (fun p ↦ Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))) =O[primesAtTop] m := by
  sorry

/-- Lower bound: $(\log p / \log \log p)^2 \ll m(p)$ [He26, Theorem 1.2], [HY26, Theorem 1.1].
The linked formal proof is He's. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-08-18-000003"]
theorem green_27.variants.lower_he26_hy26 :
  ∃ c > (0 : ℝ), ∀ᶠ p : ℕ in primesAtTop,
    c * (Real.log (p : ℝ) / Real.log (Real.log (p : ℝ))) ^ 2 ≤ m p := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- Upper bound: $m(p) \ll (\log p)^2$ [Be23, Theorem 5]. -/
@[category research solved, AMS 5 11,
  formal_proof using lean4 at "https://github.com/mkwatson/unique-sums-notes/blob/d4383f93a52e3a916ccce78d5fb7739c3bf3dabc/Green27Upper/Theorem.lean#L26"]
theorem green_27.variants.upper_be23 :
  m =O[primesAtTop] upperBest := by
  sorry

/-- Previous best-known lower bound $\log p \ll m(p)$ from [St76]. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000015"]
theorem green_27.variants.previous_lower :
  (fun p ↦ Real.log (p : ℝ)) =O[primesAtTop] m := by
  sorry

/-- Previous best-known upper bound $m(p) \ll \sqrt{p}$ from [Be23]. -/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000015"]
theorem green_27.variants.previous_upper :
  m =O[primesAtTop] (fun p ↦ Real.sqrt (p : ℝ)) := by
  sorry

/-
### Values at small primes

The statements above are asymptotic. The declarations below pin `m` down at `p = 3, 5, 7`,
against the values recorded in [A398173]. Every proof is a finite computation checked by the
kernel.

The whole subset lattice of `ZMod p` is small enough to decide for these primes, so these are
exact values: both `m p ≤ k` and `k ≤ m p`. They fix the reading of the definition in both
directions, which an upper bound alone would not do.
-/

/-- An explicit `3`-element subset of `ZMod 3` in which no element of `A + A` has a unique
representation. -/
def witness3 : Finset (ZMod 3) := {0, 1, 2}

set_option synthInstance.maxSize 1000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- $m(3) = 3$, by exhibiting a set of size `3` and checking that no smaller set works. -/
@[category test, AMS 5 11]
theorem m_3_eq : m 3 = 3 := by
  have key : ∀ A : Finset (ZMod 3), 2 ≤ A.card → HasNoUniqueRepresentation A → 3 ≤ A.card := by
    simp only [HasNoUniqueRepresentation, allUniqueSums, Set.eq_empty_iff_forall_notMem,
      Set.mem_ofPred_eq, Finset.mem_coe, not_exists, not_and]
    decide
  have hw : HasNoUniqueRepresentation witness3 := by
    rw [HasNoUniqueRepresentation, Set.eq_empty_iff_forall_notMem]
    simp only [allUniqueSums, Set.mem_ofPred_eq, Finset.mem_coe, not_exists, not_and]
    decide
  have hcard : witness3.card = 3 := by decide
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro x ⟨A, -, -, rfl⟩; positivity⟩
      ⟨witness3, by decide, hw, by norm_num [hcard]⟩
  · refine le_csInf ⟨_, witness3, by decide, hw, rfl⟩ ?_
    rintro x ⟨A, hA2, hA, rfl⟩
    exact_mod_cast key A hA2 hA

/-- An explicit `4`-element subset of `ZMod 5` in which no element of `A + A` has a unique
representation. -/
def witness5 : Finset (ZMod 5) := {0, 1, 2, 3}

set_option synthInstance.maxSize 1000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- $m(5) = 4$, by exhibiting a set of size `4` and checking that no smaller set works. -/
@[category test, AMS 5 11]
theorem m_5_eq : m 5 = 4 := by
  have key : ∀ A : Finset (ZMod 5), 2 ≤ A.card → HasNoUniqueRepresentation A → 4 ≤ A.card := by
    simp only [HasNoUniqueRepresentation, allUniqueSums, Set.eq_empty_iff_forall_notMem,
      Set.mem_ofPred_eq, Finset.mem_coe, not_exists, not_and]
    decide
  have hw : HasNoUniqueRepresentation witness5 := by
    rw [HasNoUniqueRepresentation, Set.eq_empty_iff_forall_notMem]
    simp only [allUniqueSums, Set.mem_ofPred_eq, Finset.mem_coe, not_exists, not_and]
    decide
  have hcard : witness5.card = 4 := by decide
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro x ⟨A, -, -, rfl⟩; positivity⟩
      ⟨witness5, by decide, hw, by norm_num [hcard]⟩
  · refine le_csInf ⟨_, witness5, by decide, hw, rfl⟩ ?_
    rintro x ⟨A, hA2, hA, rfl⟩
    exact_mod_cast key A hA2 hA

/-- An explicit `5`-element subset of `ZMod 7` in which no element of `A + A` has a unique
representation. -/
def witness7 : Finset (ZMod 7) := {0, 1, 2, 3, 4}

set_option synthInstance.maxSize 1000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- $m(7) = 5$, by exhibiting a set of size `5` and checking that no smaller set works. -/
@[category test, AMS 5 11]
theorem m_7_eq : m 7 = 5 := by
  have key : ∀ A : Finset (ZMod 7), 2 ≤ A.card → HasNoUniqueRepresentation A → 5 ≤ A.card := by
    simp only [HasNoUniqueRepresentation, allUniqueSums, Set.eq_empty_iff_forall_notMem,
      Set.mem_ofPred_eq, Finset.mem_coe, not_exists, not_and]
    decide
  have hw : HasNoUniqueRepresentation witness7 := by
    rw [HasNoUniqueRepresentation, Set.eq_empty_iff_forall_notMem]
    simp only [allUniqueSums, Set.mem_ofPred_eq, Finset.mem_coe, not_exists, not_and]
    decide
  have hcard : witness7.card = 5 := by decide
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro x ⟨A, -, -, rfl⟩; positivity⟩
      ⟨witness7, by decide, hw, by norm_num [hcard]⟩
  · refine le_csInf ⟨_, witness7, by decide, hw, rfl⟩ ?_
    rintro x ⟨A, hA2, hA, rfl⟩
    exact_mod_cast key A hA2 hA

end Green27
