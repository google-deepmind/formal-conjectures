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
# Erdős Problem 459

*References:*
- [erdosproblems.com/459](https://www.erdosproblems.com/459)
- [ErGr80] P. Erdős and R. L. Graham, *Old and new problems and results in combinatorial number
  theory*, Monographies de L'Enseignement Mathématique 28 (1980), p.91.
- [OEIS A289280](https://oeis.org/A289280)
-/

@[expose] public section

namespace Erdos459

/--
The function from the problem, in its equivalent form: `f u` is the smallest `v > u` all of whose
prime factors divide `u`. (Equivalently, `f u` is the largest `v` such that no `m ∈ (u, v)` is
composed entirely of primes dividing `u * v`.)
-/
noncomputable def f (u : ℕ) : ℕ := sInf {v | u < v ∧ v.primeFactors ⊆ u.primeFactors}

/-- For composite $u$, multiplying by its least prime factor gives an admissible value
strictly below $u^2$. -/
@[category API, AMS 11]
theorem f_lt_sq_of_not_prime {u : ℕ} (hu : 2 ≤ u) (h : ¬ u.Prime) : f u < u ^ 2 := by
  have hu0 : 0 < u := by omega
  have hp : 1 < u.minFac := (Nat.minFac_prime (by omega : u ≠ 1)).one_lt
  calc
    f u ≤ u * u.minFac := by
      unfold f
      apply Nat.sInf_le
      refine ⟨?_, ?_⟩
      · simpa using (mul_lt_mul_of_pos_left hp hu0)
      · intro q hq
        obtain ⟨hq', hd, _⟩ := Nat.mem_primeFactors.mp hq
        exact Nat.mem_primeFactors.mpr
          ⟨hq', (hq'.dvd_mul.mp hd).elim id (fun hqf => hqf.trans (Nat.minFac_dvd u)), hu0.ne'⟩
    _ < u ^ 2 := by
      rw [pow_two]
      exact mul_lt_mul_of_pos_left ((Nat.not_prime_iff_minFac_lt hu).mp h) hu0

/--
Let $f(u)$ be the largest $v$ such that no $m\in (u,v)$ is composed entirely of primes dividing
$uv$. Estimate $f(u)$.

The estimate $u + 2 \le f(u) \le u^2$ holds for every $u \ge 2$. The upper bound is attained
when $u$ is prime, and the lower bound when $u = 2^k - 2$ with $k \ge 2$; Cambie further showed
that $f(n) = (1 + o(1))n$ for almost all $n$.
-/
@[category research solved, AMS 11]
theorem erdos_459 {u : ℕ} (hu : 2 ≤ u) : u + 2 ≤ f u ∧ f u ≤ u ^ 2 := by
  have hsq : u ^ 2 ∈ {v : ℕ | u < v ∧ v.primeFactors ⊆ u.primeFactors} := by
    refine ⟨by nlinarith [Nat.mul_le_mul_right u hu], ?_⟩
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpp.dvd_of_dvd_pow hd, by omega⟩
  unfold f
  refine ⟨le_csInf ⟨_, hsq⟩ ?_, Nat.sInf_le hsq⟩
  rintro v ⟨hv, hsub⟩
  by_contra! h
  obtain rfl : v = u + 1 := by omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : u + 1 ≠ 1)
  have hm : p ∈ (u + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
  have hpu := (Nat.mem_primeFactors.mp (hsub hm)).2.1
  exact hp.ne_one (by simpa using Nat.dvd_sub hd hpu)

/--
The upper bound $f u ≤ u ^ 2$ is attained exactly when `u` is prime: $f p = p ^ 2$.
-/
@[category research solved, AMS 11]
theorem erdos_459.variants.upper_tight {p : ℕ} (hp : p.Prime) : f p = p ^ 2 := by
  unfold f
  apply IsLeast.csInf_eq
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [pow_two] using (mul_lt_mul_of_pos_left hp.one_lt hp.pos)
  · intro q hq
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hprime, hprime.dvd_of_dvd_pow hdvd, hp.ne_zero⟩
  · rintro n ⟨hn, hsub⟩
    have hnpos := lt_trans hp.pos hn
    have hd {d : ℕ} (hdn : d ∣ n) (hd₁ : d ≠ 1) : p ∣ d := by
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd₁
      have hqn : q ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, dvd_trans hqd hdn, hnpos.ne'⟩
      have he : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
        (Nat.mem_primeFactors.mp (hsub hqn)).2.1
      simpa only [he] using hqd
    obtain ⟨k, rfl⟩ := hd (dvd_refl n) (ne_of_gt (hp.one_lt.trans hn))
    have hk : k ≠ 1 := by rintro rfl; simp at hn
    obtain ⟨j, rfl⟩ := hd (d := k) ⟨p, Nat.mul_comm _ _⟩ hk
    exact Nat.le_of_dvd hnpos ⟨j, by ring⟩

end Erdos459
