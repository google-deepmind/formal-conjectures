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
# Conjectures associated with A101779

$a(n)$ is the least $k$ such that all of $k, 2k+1, 3k+2, ..., nk+n-1$ are primes,
or $0$ if no such $k$ is found.
It is conjectured $k$ always exists.

*References:*
- [A101779](https://oeis.org/A101779)
-/

@[expose] public section

namespace OeisA101779

open Nat Set
open scoped Nat.Prime

/--
A101779: `Ak n k` is true if for all $i$ from $1$ to $n$, $i \cdot k + (i - 1)$ is prime.
-/
def Ak (n k : ℕ) : Prop :=
  ∀ (i : ℕ), 1 ≤ i → i ≤ n → (i * k + (i - 1)).Prime

instance : DecidableRel Ak :=
  inferInstanceAs <| ∀ n k, Decidable <| ∀ (i : ℕ), 1 ≤ i → i ≤ n → (i * k + (i - 1)).Prime

/--
The primary defining sequence `a`.
$a(n)$ is the least $k$ such that all of $k, 2k+1, 3k+2, \ldots, nk+n-1$ are primes,
or $0$ if no such $k$ is found.
-/
noncomputable def a (n : ℕ) : ℕ :=
  sInf { k : ℕ | Ak n k }

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := IsLeast.csInf_eq <| by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := IsLeast.csInf_eq <| by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := IsLeast.csInf_eq <| by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 5 := IsLeast.csInf_eq <| by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 5 := IsLeast.csInf_eq <| by decide

/-- The linear forms in A101779 have no fixed prime divisor. At $k=p-1$ each
value is congruent to $-1$ modulo $p$. -/
@[category API, AMS 11]
lemma admissible (n p : ℕ) (hp : p.Prime) :
    ∃ k : ℕ, ¬ p ∣ ∏ i : Fin n, ((i.val + 1) * k + i.val) := by
  refine ⟨p - 1, ?_⟩
  intro h
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have hd : p ∣ (i.val + 1) * (p - 1) + i.val + 1 := by
    rw [show (i.val + 1) * (p - 1) + i.val + 1 = (i.val + 1) * (p - 1 + 1) by ring,
      Nat.sub_add_cancel hp.pos]
    exact dvd_mul_left _ _
  exact hp.ne_one (Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_sub hd hi))

/-- The prime tuples conjecture implies existence of a starting value for every length.
See `PrimeTuplesConjecture.prime_tuples_conjecture`. -/
@[category test, AMS 11]
theorem conjecture_of_prime_tuples
    (h : ∀ {m : ℕ}, 2 ≤ m → ∀ (u : Fin m → ℕ+) (v : Fin m → ℕ),
      (∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ ∏ i, (u i * k + v i)) →
      Set.Infinite {k : ℕ | ∀ i, (u i * k + v i).Prime}) :
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, Ak n k := by
  intro n hn
  by_cases hn' : 2 ≤ n
  · obtain ⟨k, hk⟩ := (h hn' (fun i ↦ ⟨i.val + 1, Nat.succ_pos _⟩)
      (fun i ↦ i.val) (admissible n)).nonempty
    refine ⟨k, ?_⟩
    intro i hi hin
    have hki : ((i - 1 + 1) * k + (i - 1)).Prime := hk ⟨i - 1, by omega⟩
    rwa [Nat.sub_add_cancel hi] at hki
  · have : n = 1 := by omega
    subst n
    exact ⟨2, by decide⟩

/-- A witness for length $n$ must be at least $n$. Otherwise the term at
$i = k+1$ would be $k(k+2)$. -/
@[category API, AMS 11]
lemma Ak.le {n k : ℕ} (h : Ak n k) : n ≤ k := by
  by_contra! hlt
  have hk : k.Prime := by simpa using h 1 le_rfl (by omega)
  have hc := h (k + 1) (by omega) hlt
  rw [Nat.add_sub_cancel, show (k + 1) * k + k = k * (k + 2) by ring] at hc
  exact Nat.not_prime_mul hk.ne_one (by omega) hc

/-- A101779 implies infinitude of Sophie Germain primes, the assertion
`Dickson.infinite_safe_primes`. -/
@[category test, AMS 11]
theorem infinite_safe_primes_of_conjecture (h : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, Ak n k) :
    Set.Infinite {k : ℕ | k.Prime ∧ (2 * k + 1).Prime} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  obtain ⟨k, hk⟩ := h (b + 2) (by omega)
  have h₁ : k.Prime := by simpa using hk 1 le_rfl (by omega)
  have h₂ : (2 * k + 1).Prime := hk 2 (by omega) (by omega)
  have hkb : k ≤ b := hb (show k ∈ {k : ℕ | k.Prime ∧ (2 * k + 1).Prime} from ⟨h₁, h₂⟩)
  have := hk.le
  omega

/--
It is conjectured k always exists.
-/
@[category research open, AMS 11]
theorem conjecture : ∀ (n : ℕ), 1 ≤ n → ∃ k : ℕ, Ak n k := by
  sorry

end OeisA101779
