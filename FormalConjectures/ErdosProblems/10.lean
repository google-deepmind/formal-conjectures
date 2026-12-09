/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 10

*References:*
- [erdosproblems.com/10](https://www.erdosproblems.com/10)
- [Cr71] Crocker, R., On the sum of a prime and of two powers of two. Pacific J. Math. 36 (1971),
  103-107.
- [Ga75] Gallagher, P. X., Primes and powers of 2. Acta Arith. 29 (1976), 353-370.
- [GrSo98] Granville, A. and Soundararajan, K., A binary additive problem of Erdős and the
  order of $2$ mod $p^2$. Ramanujan J. 2 (1998), 283-298.
-/

@[expose] public section

open Filter

namespace Erdos10

/--
The set of natural numbers that can be written as a sum
of a prime and at most $k$ powers of $2$.
-/
abbrev sumPrimeAndTwoPows (k : ℕ) : Set ℕ :=
  { p + (pows.map (2 ^ ·)).sum | (p : ℕ) (pows : Multiset ℕ) (_ : p.Prime)
    (_ : pows.card ≤ k)}

/-- A prime is the sum of a prime and no powers of $2$. -/
@[category test, AMS 5 11]
theorem two_mem_sumPrimeAndTwoPows_zero : 2 ∈ sumPrimeAndTwoPows 0 :=
  ⟨2, 0, Nat.prime_two, by simp, by simp⟩

/-- $1$ is smaller than every prime, so it lies in no `sumPrimeAndTwoPows k`. -/
@[category test, AMS 5 11]
theorem one_not_mem_sumPrimeAndTwoPows (k : ℕ) : 1 ∉ sumPrimeAndTwoPows k := by
  rintro ⟨p, pows, hp, -, h⟩
  have : 2 ≤ p := hp.two_le
  omega

/--
Is there some $k$ such that every large integer is the sum of a prime and at most $k$
powers of $2$?
-/
@[category research open, question, AMS 5 11]
theorem erdos_10 : ∃ k, ∀ᶠ n : ℕ in atTop, n ∈ sumPrimeAndTwoPows k := by
  sorry

/--
Gallagher [Ga75] has shown that for any $ϵ > 0$ there exists $k(ϵ)$
such that the set of integers which are the sum of a prime and at most $k(ϵ)$
many powers of $2$ has lower density at least $1 - ϵ$.

Ref: Gallagher, P. X., _Primes and powers of 2_.
-/
@[category research solved, AMS 5 11]
theorem erdos_10.variants.gallagher (ε : ℝ)
    (hε : 0 < ε) : ∃ k, 1 - ε ≤ (sumPrimeAndTwoPows k).lowerDensity := by
  sorry

/--
Granville and Soundararajan [GrSo98] have conjectured that at most $3$
powers of $2$ suffice for all odd integers, and hence at most $4$ powers of $2$
suffice for all even integers.

Ref: Granville, A. and Soundararajan, K., _A Binary Additive Problem of Erdős and the Order of $2$ mod $p^2$_
-/
@[category research open, AMS 5 11]
theorem erdos_10.variants.granville_soundararajan_odd :
    {n : ℕ | Odd n ∧ 1 < n} ⊆ sumPrimeAndTwoPows 3 ∧
      {n : ℕ | Even n ∧ n ≠ 0} ⊆ sumPrimeAndTwoPows 4 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Bogdan Grechuk has observed that `1117175146` is not the sum of a prime
and at most $3$ powers of $2$.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://github.com/linrock/math-proofs/blob/bed1ae569eaac7109327f644fa149b902b562873/erdos-10/Solution.lean#L36"]
theorem erdos_10.variants.grechuk_example :
    1117175146 ∉ sumPrimeAndTwoPows 3 := by
  sorry

/--
There are infinitely many even integers not the sum of a prime and $2$ powers of $2$
-/
@[category research solved, AMS 5 11]
theorem erdos_10.variants.two_pows :
    Set.Infinite <| {n : ℕ | Even n} \ sumPrimeAndTwoPows 2 := by
  let m : ℕ := 32 * 5592405 * 257
  let r : ℕ := 7199462048
  let a (i : Fin 54) : ℕ := if i = 53 then 0 else 2 ^ i.val
  have cert : ∀ i, (∃ j, a i * 2 ≡ a j [MOD m]) ∧ ∀ j, ∃ d ∈ ({2, 3, 5, 7, 13, 17, 241, 257} : Finset ℕ),
      1 < d ∧ d ∣ m ∧ r ≡ a i + a j [MOD d] ∧ ¬ (d + (a i + a j) ≡ r [MOD m]) := by
    dsimp only [a, m, r]; intro i; fin_cases i <;> decide +kernel
  let f : ℕ → Fin 54 := Nat.rec 0 fun _ i => (cert i).1.choose
  have power : ∀ k : ℕ, 2 ^ k ≡ a (f k) [MOD m] :=
    Nat.rec (by rfl) fun k h => (h.mul (Nat.ModEq.refl 2)).trans (cert (f k)).1.choose_spec
  intro hf; obtain ⟨b, hb⟩ := hf.bddAbove
  refine (show ¬ m * b + r ≤ b by norm_num [m, r] <;> omega) (hb ⟨⟨m / 2 * b + r / 2, ?_⟩, ?_⟩)
  · norm_num [m, r] <;> omega
  rintro ⟨p, s, hp, hc, he⟩
  obtain ⟨i, j, hs⟩ : ∃ i j, (s.map (2 ^ ·)).sum ≡ a i + a j [MOD m] := by
    rcases s with ⟨_ | ⟨x, _ | ⟨y, _ | ⟨_, t⟩⟩⟩⟩
    · exact ⟨53, 53, rfl⟩
    · exact ⟨f x, 53, by simpa [a] using power x⟩
    · exact ⟨f x, f y, by simpa using (power x).add (power y)⟩
    · change t.length + 3 ≤ 2 at hc; omega
  have h : p + (a i + a j) ≡ r [MOD m] := ((Nat.ModEq.refl p).add hs.symm).trans (by
    rw [he]; change (m * b + r) % m = r % m; rw [Nat.add_mod] <;> simp)
  obtain ⟨d, _, hd, hm, hr, hn⟩ := (cert i).2 j
  have hdvd : d ∣ p := by
    simpa using (Nat.modEq_iff_dvd' (Nat.le_add_left _ _)).mp ((h.of_dvd hm).trans hr).symm
  exact hn (by rwa [((Nat.dvd_prime hp).mp hdvd).resolve_left (ne_of_gt hd)])

set_option linter.style.formal_proof_palomar false in
/--
Bogdan Grechuk has observed that $1117175146$ is not the sum of a prime and at most $3$
powers of $2$, and pointed out that parity considerations, coupled with the fact that there
are many integers not the sum of a prime and $2$ powers of $2$ suggest that there exist
infinitely many even integers which are not the sum of a prime and at most $3$ powers of $2$.

This follows from Crocker's construction [Cr71] of infinitely many odd $t \equiv 15 \pmod{16}$
which are not the sum of a prime and $2$ powers of $2$: each such $t + 1$ is even and not the
sum of a prime and at most $3$ powers of $2$.

The linked Lean formalisation is by Daryxx, see comment section.
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://gist.github.com/DaryxXx/e112c74cc648b08a420b0959315cf65f/4b347897ff1811f1db1d82594c581f54b8f31b7d#file-main-lean-L2287"]
theorem erdos_10.variants.grechuk :
    Set.Infinite <| {n : ℕ | Even n} \ sumPrimeAndTwoPows 3 := by
  sorry

end Erdos10
