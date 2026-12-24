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
# Schinzel's iterated sum-of-divisors conjecture

Write $\sigma^{(k)}$ for the $k$-fold iterate of the sum-of-divisors function $\sigma$. Mąkowski
and Schinzel asked whether
$$\liminf_{n \to \infty} \frac{\sigma^{(k)}(n)}{n} < \infty$$
for every $k \ge 1$. The case $k = 1$ is elementary, and they proved the stronger statement
$\liminf \sigma^{(2)}(n) / n = 1$. Maier proved the case $k = 3$ unconditionally [Mai84,
Theorem 1]. The conjecture remains open for every $k \ge 4$.

*Reference:* [MaSc64] A. Mąkowski and A. Schinzel, *On the functions $\varphi(n)$ and $\sigma(n)$*,
Colloq. Math. **13** (1964), 95–99.
[Mai84] H. Maier, *On the third iterates of the $\varphi$- and $\sigma$-functions*,
Colloq. Math. **49** (1984), 123–130. [doi:10.4064/cm-49-1-123-130](https://doi.org/10.4064/cm-49-1-123-130)
-/

@[expose] public section

namespace SchinzelIteratedSigmaConjecture

/-- The `k`-fold iterate of the sum-of-divisors function. -/
def iteratedSigma (k n : ℕ) : ℕ :=
  (fun m => ArithmeticFunction.sigma 1 m)^[k] n

/-- Every positive integer is at most the sum of its positive divisors. -/
@[category API, AMS 11]
lemma le_sigma_one {m : ℕ} (hm : 1 ≤ m) : m ≤ ArithmeticFunction.sigma 1 m := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self m (by omega))

/-- The zeroth iterate is the identity. -/
@[category test, AMS 11]
theorem iteratedSigma_zero (n : ℕ) : iteratedSigma 0 n = n :=
  rfl

/-- Every iterate fixes $1$, since $\sigma(1) = 1$. -/
@[category test, AMS 11]
theorem iteratedSigma_at_one (k : ℕ) : iteratedSigma k 1 = 1 :=
  Function.iterate_fixed (ArithmeticFunction.sigma_one 1) k

/-- For every $k$ and every $n \ge 1$, one has $n \le \sigma^{(k)}(n)$. -/
@[category test, AMS 11]
theorem le_iteratedSigma (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : n ≤ iteratedSigma k n := by
  induction k with
  | zero => simp [iteratedSigma]
  | succ k ih =>
    have hpos : 1 ≤ iteratedSigma k n := hn.trans ih
    have hstep : iteratedSigma (k + 1) n = ArithmeticFunction.sigma 1 (iteratedSigma k n) :=
      Function.iterate_succ_apply' _ _ _
    rw [hstep]
    exact ih.trans (le_sigma_one hpos)

/-- More iterations of $\sigma$ can only increase the value, for $n \ge 1$. -/
@[category test, AMS 11]
theorem iteratedSigma_mono_iter {n k m : ℕ} (hn : 1 ≤ n) (hkm : k ≤ m) :
    iteratedSigma k n ≤ iteratedSigma m n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have hiter : iteratedSigma (k + d) n = iteratedSigma d (iteratedSigma k n) := by
    simp only [iteratedSigma, add_comm k d, Function.iterate_add_apply]
  rw [hiter]
  exact le_iteratedSigma d (hn.trans (le_iteratedSigma k hn))

/-- The case $k = 1$: arbitrarily large primes $p$ satisfy $\sigma(p) = p + 1 \le 2p$. -/
@[category test, AMS 11]
theorem schinzel_iterated_sigma_k_one :
    ∃ C : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ iteratedSigma 1 n ≤ C * n := by
  refine ⟨2, fun N => ?_⟩
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  refine ⟨p, hpN, ?_⟩
  have hσ : ArithmeticFunction.sigma 1 p = p + 1 := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow (p := p) (i := 1) hp
  have hp2 : 2 ≤ p := hp.two_le
  simp only [iteratedSigma, Function.iterate_one]
  rw [hσ]
  omega

/--
Schinzel's iterated sum-of-divisors conjecture. For every $k \ge 1$,
$\liminf_{n \to \infty} \sigma^{(k)}(n) / n < \infty$.
-/
@[category research open, AMS 11]
theorem schinzel_iterated_sigma_conjecture :
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ iteratedSigma k n ≤ C * n := by
  sorry

end SchinzelIteratedSigmaConjecture
