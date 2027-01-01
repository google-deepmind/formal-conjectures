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
# Erdős Problem 1114

*References:*
- [erdosproblems.com/1114](https://www.erdosproblems.com/1114)
- [Ba60b] Bálint, Elemér, *Proof of a conjecture of P. Erdős* (Hungarian: *Erdős Pál egy
  sejtésének bizonyítása*). Mat. Lapok 11 (1960), 33-40.
- [Lo76] Lorch, L., *Some monotonicity properties of polynomials with equally spaced zeros*.
  Acta Math. Acad. Sci. Hungar. 27 (1976), 293-300.
-/

@[expose] public section

open scoped Polynomial

namespace Erdos1114

/-- `RightGapMonotone N b` is about the points `b 0 < b 1 < ⋯ < b (N - 1)` (the zeros of the
derivative). The gaps `b (i + 1) - b i` do not decrease as `i` increases through the right half:
for all `i` with `N ≤ 2 * (i + 1)` such that the next gap `b (i + 2) - b (i + 1)` exists. The
first such gap is the middle one, centred at the midpoint, when `N` is even, and the gap
starting at the midpoint `b ((N - 1) / 2)` when `N` is odd. -/
def RightGapMonotone (N : ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, i + 2 < N → N ≤ 2 * (i + 1) →
    b (i + 1) - b i ≤ b (i + 2) - b (i + 1)

/-- `GapSymmetric N b` says that the sequence of gaps of `b 0, …, b (N - 1)` is a palindrome:
the gap `b (i + 1) - b i` equals its mirror image `b (N - 1 - i) - b (N - 2 - i)`. Together with
`RightGapMonotone` this says that the gaps do not decrease from the midpoint towards either
endpoint. -/
def GapSymmetric (N : ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, i + 1 < N →
    b (i + 1) - b i = b (N - 1 - i) - b (N - 2 - i)

set_option linter.style.formal_proof_palomar false in
/--
Let $f(x)\in \mathbb{R}[x]$ be a polynomial of degree $n$ whose roots $\{a_0<\cdots<a_n\}$ are
all real and form an arithmetic progression.

The differences between consecutive zeros of $f'(x)$, beginning from the midpoint of $(a_0,a_n)$
towards the endpoints, are monotonically increasing.

Proved by Bálint [Ba60b]; some generalisations were given by Lorch [Lo76]. We take $f$ of
degree $N+1$ with the $N+1$ roots $a+jd$ ($0\le j\le N$, $d>0$), since the number of roots must
equal the degree, and read "increasing" as non-decreasing. Here `b k` is the zero of $f'$ in
$(a+kd,a+(k+1)d)$, which exists and is the only zero there by Rolle's theorem (see
`erdos_1114.variants.rolle`).
-/
@[category research solved, AMS 12 26, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1114.lean#L1606"]
theorem erdos_1114 {N : ℕ} (hN : 0 < N) {a d : ℝ} (hd : 0 < d) {f : ℝ[X]} {b : ℕ → ℝ}
    (hdegree : f.natDegree = N + 1)
    (hroots : ∀ j : ℕ, j ≤ N → f.eval (a + d * j) = 0)
    (hb : ∀ k : ℕ, k < N → b k ∈ Set.Ioo (a + d * k) (a + d * (k + 1)))
    (hderiv : ∀ k : ℕ, k < N → f.derivative.eval (b k) = 0) :
    RightGapMonotone N b ∧ GapSymmetric N b := by
  sorry

/--
All the zeros of $f'(x)$ are all distinct real numbers in $(a_0,a_n)$ by Rolle's theorem.

Precisely, for $f$ as in `erdos_1114` (degree $N+1$, roots $a+jd$ for $0\le j\le N$), each
interval $(a+kd,a+(k+1)d)$ with $k<N$ contains exactly one zero of $f'$, and every zero of $f'$
lies in one of these intervals.
-/
@[category textbook, AMS 12 26]
theorem erdos_1114.variants.rolle {N : ℕ} {a d : ℝ} (hd : 0 < d) {f : ℝ[X]}
    (hdegree : f.natDegree = N + 1)
    (hroots : ∀ j : ℕ, j ≤ N → f.eval (a + d * j) = 0) :
    (∀ k : ℕ, k < N →
      ∃! x : ℝ, x ∈ Set.Ioo (a + d * k) (a + d * (k + 1)) ∧ f.derivative.eval x = 0) ∧
    (∀ x : ℝ, f.derivative.eval x = 0 →
      ∃ k : ℕ, k < N ∧ x ∈ Set.Ioo (a + d * k) (a + d * (k + 1))) := by
  -- Rolle's theorem gives a zero `c k` of `f'` in each interval.
  have hex : ∀ k : ℕ, k < N →
      ∃ c ∈ Set.Ioo (a + d * k) (a + d * (k + 1)), f.derivative.eval c = 0 := by
    intro k hk
    have h1 := hroots (k + 1) hk
    push_cast at h1
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero (f := fun x => f.eval x) (by nlinarith)
      f.continuous.continuousOn ((hroots k hk.le).trans h1.symm)
    exact ⟨c, hc, by rwa [Polynomial.deriv] at hc0⟩
  choose! c hc hc0 using hex
  -- The intervals are pairwise disjoint.
  have huniq : ∀ j k : ℕ, ∀ x ∈ Set.Ioo (a + d * j) (a + d * (j + 1)),
      x ∈ Set.Ioo (a + d * k) (a + d * (k + 1)) → j = k := by
    intro j k x hj hk
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      nlinarith [hj.2, hk.1]
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      nlinarith [hk.2, hj.1]
  -- `f'` is nonzero of degree at most `N`, so these `N` zeros are all of its zeros.
  have hf' : f.derivative ≠ 0 := fun h => by
    have := Polynomial.derivative_eq_zero.mp h
    omega
  have hall : (Finset.range N).image c = f.derivative.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun k hk => ?_) ?_
    · simpa [hf'] using hc0 k (Finset.mem_range.mp hk)
    rw [Finset.card_image_of_injOn (f := c) (s := Finset.range N) fun j hj k hk hjk =>
      huniq j k _ (hc j (by simpa using hj)) (hjk ▸ hc k (by simpa using hk)), Finset.card_range]
    have := Polynomial.natDegree_derivative_lt (p := f) (by omega)
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by omega))
  have hzero : ∀ x : ℝ, f.derivative.eval x = 0 → ∃ k < N, c k = x := fun x hx => by
    have : x ∈ (Finset.range N).image c := by rw [hall]; simpa [hf'] using hx
    simpa using this
  refine ⟨fun k hk => ⟨c k, ⟨hc k hk, hc0 k hk⟩, ?_⟩, fun x hx => ?_⟩
  · rintro x ⟨hx, hx0⟩
    obtain ⟨j, hj, rfl⟩ := hzero x hx0
    rw [huniq j k _ (hc j hj) hx]
  · obtain ⟨k, hk, rfl⟩ := hzero x hx
    exact ⟨k, hk, hc k hk⟩

end Erdos1114
