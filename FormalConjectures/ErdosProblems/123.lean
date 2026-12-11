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
# Erdős Problem 123

*References:*
- [erdosproblems.com/123](https://www.erdosproblems.com/123)
- [ChYu23b] Chen, Yong-Gao and Yu, Wang-Xing, On {$d$}-complete sequences of integers, {II}. Acta
  Arith. (2023), 161--181.
- [Er92b] Erdős, Paul, Some of my favourite problems in various branches of combinatorics.
  Matematiche (Catania) (1992), 231-240.
- [Er97] Erdős, Paul, Problems in number theory. New Zealand J. Math. (1997), 155-160.
- [Er97e] Erdős, Paul, Some of my favourite unsolved problems. Math. Japon. (1997), 527-537.
- [ErLe96] Erdős, P. and Lewin, Mordechai, $d$-complete sequences of integers. Math. Comp. (1996),
  837-840.
- [MaCh16] Ma, Mi-Mi and Chen, Yong-Gao, On {$d$}-complete sequences of integers. J. Number Theory
  (2016), 1--12.
-/

@[expose] public section

open Filter
open Submonoid
open scoped Pointwise

namespace Erdos123

/--
A sequence is said to be $d$-complete if every large integer is the sum of distinct integers from the
sequence, none of which divide any other. This particular case of $d$-completeness was conjectured by
Erdős and Lewin [ErLe96], who (among other related results) prove this when $a=3$, $b=5$, and $c=7$.
-/
def IsDComplete (A : Set ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ s : Finset ℕ,
    -- The summands come from A
    (s : Set ℕ) ⊆ A ∧
    -- No summand divides another
    IsAntichain (· ∣ ·) (s : Set ℕ) ∧
    -- They sum to n
    s.sum id = n

/--
Characterizes a "snug" finite set of natural numbers:
all elements are within a multiplicative factor $(1 + ε)$ of the minimum.
Specifically, for a finite set $A$ and $ε > 0$, all $a ∈ A$ satisfy $a < (1 + ε) · min(A)$.
-/
def IsSnug (ε : ℝ) (A : Finset ℕ) : Prop :=
  ∃ hA : A.Nonempty, ∀ a ∈ A, a < (1 + ε) * A.min' hA

/--
Predicate for pairwise coprimality of three integers.
Requires all three input values to be pairwise coprime to each other.
-/
def PairwiseCoprime (a b c : ℕ) : Prop := Pairwise (Nat.Coprime.onFun ![a, b, c])

set_option linter.style.formal_proof_palomar false in
/--
Let $a, b, c$ be three integers which are pairwise coprime. Is every large integer
the sum of distinct integers of the form $a^k b^l c^m$ ($k, l, m ≥ 0$), none of which
divide any other?

Equivalently: is the set $\{a^k b^l c^m : k, l, m \geq 0\}$ d-complete?

Note: For this not to reduce to the two-integer case, we need the integers
to be greater than one and distinct.

The prize of \$250 is offered by Erdős in [Er97] and [Er97e] for a 'proof or disproof'.

The main problem was resolved in the affirmative by GPT 5.6 (prompted by Snyder).

This was formalized in Lean by Alexeev.
-/
@[category research solved, question, AMS 11, formal_proof using lean4 at
  "https://github.com/plby/lean-proofs/blob/a28a04b6b8ce43d5260a7466677c1f23833bfc38/src/latest/ErdosProblems/Erdos123.lean"]
theorem erdos_123 : ∀ a > 1, ∀ b > 1, ∀ c > 1, PairwiseCoprime a b c →
    IsDComplete (↑(powers a) * ↑(powers b) * ↑(powers c)) := by sorry

/--
Erdős and Lewin [ErLe96] proved this conjecture when $a = 3$, $b = 5$, and $c = 7$.
-/
@[category research solved, AMS 11]
theorem erdos_123.variants.erdos_lewin_3_5_7 :
    IsDComplete (↑(powers 3) * ↑(powers 5) * ↑(powers 7)) := by
  -- Instantiate the general theorem, ported in `FormalConjecturesForMathlib.NumberTheory.Erdos123`.
  have h := Erdos123Port.erdos_123 3 5 7 (by norm_num) (by norm_num) (by norm_num)
    ⟨by decide, by decide, by decide⟩
  -- The port's smooth set is the product of the three power submonoids.
  have hset : Erdos123Port.Smooth3 3 5 7 =
      ↑(powers 3) * ↑(powers 5) * ↑(powers 7) := by
    ext x
    simp only [Erdos123Port.Smooth3, Set.mem_setOf_eq]
    constructor
    · rintro ⟨k, l, m, rfl⟩
      exact Set.mem_mul.2 ⟨3 ^ k * 5 ^ l,
        Set.mem_mul.2 ⟨3 ^ k, Submonoid.mem_powers_iff.2 ⟨k, rfl⟩,
          5 ^ l, Submonoid.mem_powers_iff.2 ⟨l, rfl⟩, rfl⟩,
        7 ^ m, Submonoid.mem_powers_iff.2 ⟨m, rfl⟩, rfl⟩
    · intro hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.1 hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hy
      obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff.1 ha
      obtain ⟨l, rfl⟩ := Submonoid.mem_powers_iff.1 hb
      obtain ⟨m, rfl⟩ := Submonoid.mem_powers_iff.1 hz
      exact ⟨k, l, m, rfl⟩
  -- Convert the port's `∃ N` form of d-completeness to the `∀ᶠ` form used here.
  obtain ⟨N, hN⟩ := h
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  obtain ⟨s, hmem, hprim, hsum⟩ := hN n hn
  refine ⟨s, ?_, hprim, hsum⟩
  intro x hx
  rw [← hset]
  exact hmem x hx

/--
A simpler case: the set of numbers of the form $2^k 3^l$ ($k, l ≥ 0$) is d-complete.

This was initially conjectured by Erdős in 1992, who called it a "nice and difficult"
problem, but it was quickly proven by Jansen and others using a simple inductive argument:
- If $n = 2m$ is even, apply the inductive hypothesis to $m$ and double all summands.
- If $n$ is odd, let $3^k$ be the largest power of $3$ with $3^k ≤ n$, and apply the
  inductive hypothesis to $n - 3^k$ (which is even).
-/
@[category research solved, AMS 11]
theorem erdos_123.variants.powers_2_3 : IsDComplete (↑(powers 2) * ↑(powers 3)) := by
  refine Filter.Eventually.of_forall fun n => ?_
  obtain ⟨s, hs, hanti, hsum⟩ := Nat.exists_antichain_powers_two_three n
  refine ⟨s, fun x hx => ?_, hanti, hsum⟩
  obtain ⟨a, b, rfl⟩ := hs x hx
  exact Set.mem_mul.2 ⟨2 ^ a, Submonoid.pow_mem _ (Submonoid.mem_powers 2) a,
    3 ^ b, Submonoid.pow_mem _ (Submonoid.mem_powers 3) b, rfl⟩

/--
In [Er92b] Erdős makes the stronger conjecture (for $a=2$, $b=3$, and $c=5$) that, for any
$\epsilon>0$, all large integers $n$ can be written as the sum of distinct integers
$b_1<\cdots <b_t$ of the form $2^k3^l5^m$ where $b_t<(1+\epsilon)b_1$.
-/
@[category research open, question, AMS 11]
theorem erdos_123.variants.powers_2_3_5_snug :
    ∀ ε > 0, ∀ᶠ n in atTop,
      ∃ A : Finset ℕ, (A : Set ℕ) ⊆ ↑(powers 2) * ↑(powers 3) * ↑(powers 5) ∧ IsSnug ε A ∧
        ∑ x ∈ A, x = n := by sorry

end Erdos123
