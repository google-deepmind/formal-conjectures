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
# Log-concavity of the Boros–Moll sequences

The Boros–Moll polynomial is
$P_m(x) = 2^{-2m} \sum_{k=0}^m 2^k \binom{2m-2k}{m-k} \binom{m+k}{k} (x+1)^k$,
and $d_\ell(m)$ is the coefficient of $x^\ell$ in $P_m(x)$. For a sequence $(a_i)_{i \ge 0}$ let
$\mathcal L(a)_i = a_i^2 - a_{i-1} a_{i+1}$ with the convention $a_{-1} = 0$. A sequence is
infinitely log-concave if $\mathcal L^k(a)$ is nonnegative for every $k \ge 1$. Boros and Moll
conjectured that $(d_\ell(m))_{\ell \ge 0}$ is infinitely log-concave for every $m$. The paper
also conjectures that, for each $\ell \ge 1$, the ratios
$d_\ell(m-1) d_\ell(m+1) / d_\ell(m)^2$ for $m \ge \ell + 1$ form a log-concave sequence.

*Reference:*
[The extended reverse ultra log-concavity of transposed Boros-Moll sequences](https://arxiv.org/abs/2406.13790)

**The extended reverse ultra log-concavity of transposed Boros-Moll sequences**
by *James J. Y. Zhao*
-/

@[expose] public section

open Finset

namespace Arxiv.«2406.13790»

/-- The Boros–Moll number $d_\ell(m)$, the coefficient of $x^\ell$ in the Boros–Moll
polynomial $P_m(x)$. It vanishes for $\ell > m$. -/
def borosMoll (ℓ m : ℕ) : ℚ :=
  (1 / 4 : ℚ) ^ m * ∑ k ∈ Icc ℓ m,
    (2 : ℚ) ^ k * (Nat.choose (2 * m - 2 * k) (m - k)) * (Nat.choose (m + k) k) *
      (Nat.choose k ℓ)

/-- The log-concavity operator $\mathcal L(a)_i = a_i^2 - a_{i-1} a_{i+1}$ with $a_{-1} = 0$. -/
def logConcaveOp (a : ℕ → ℚ) : ℕ → ℚ :=
  fun i => a i ^ 2 - (if i = 0 then 0 else a (i - 1)) * a (i + 1)

/-- A sequence is infinitely log-concave if every iterate $\mathcal L^k$, $k \ge 1$, of the
log-concavity operator is nonnegative. -/
def IsInfinitelyLogConcave (a : ℕ → ℚ) : Prop :=
  ∀ k : ℕ, ∀ i : ℕ, 0 ≤ (logConcaveOp^[k + 1] a) i

/-- The Boros–Moll conjecture: for every `m`, the sequence $(d_\ell(m))_{\ell \ge 0}$ is
infinitely log-concave. -/
@[category research open, AMS 5]
theorem borosMoll_infinitelyLogConcave (m : ℕ) :
    IsInfinitelyLogConcave (fun ℓ => borosMoll ℓ m) := by
  sorry

/-- The ratio $d_\ell(m-1) d_\ell(m+1) / d_\ell(m)^2$. -/
noncomputable def borosMollRatio (ℓ m : ℕ) : ℚ :=
  borosMoll ℓ (m - 1) * borosMoll ℓ (m + 1) / borosMoll ℓ m ^ 2

/-- Conjecture 4.2 of the paper: for each `ℓ ≥ 1`, the sequence of ratios
$d_\ell(m-1) d_\ell(m+1) / d_\ell(m)^2$, $m \ge \ell + 1$, is log-concave. -/
@[category research open, AMS 5]
theorem borosMollRatio_logConcave (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (m : ℕ) (hm : ℓ + 2 ≤ m) :
    borosMollRatio ℓ (m - 1) * borosMollRatio ℓ (m + 1) ≤ borosMollRatio ℓ m ^ 2 := by
  sorry

end Arxiv.«2406.13790»
