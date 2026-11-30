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
# Quantum Hamming bound for degenerate quantum codes

A nondegenerate $q$-ary quantum error-correcting code $((n, K, d))_q$ correcting $t < d/2$ errors
satisfies the quantum Hamming bound
$$K \sum_{j=0}^{t} (q^2 - 1)^j \binom{n}{j} \le q^n.$$
Whether the same bound holds for all **degenerate** quantum codes with $K > 1$ has been a
long-standing open problem in quantum coding theory (Open Quantum Problems catalog `A30`).

For binary (qubit, $q = 2$) codes, Zhang and Chen (`arXiv:2606.15558v1`) proved the bound for
every correction radius $t$ via the Li–Xing Krawtchouk linear-programming overlap inequality
$V(n, t)\, I(n, s, t) \le L_t(n, s)^2$ at all lengths $6t \le n + 1$ allowed by Rains' shadow
bound. A follow-up preprint [ZC26b] addresses arbitrary local dimension $q \ge 3$ and has not
yet been formalized in Lean.

*References:*
- [arxiv/2606.15558](https://arxiv.org/abs/2606.15558)
  **Degeneracy cannot violate the quantum Hamming bound** by *Y.-X. Zhang and J.-L. Chen* (2026).
- [ZC26b] Y.-X. Zhang and J.-L. Chen, *The quantum Hamming bound in arbitrary local dimension*,
  [arXiv:2606.22538v2](https://arxiv.org/abs/2606.22538v2) (2026).
- [LX09] Z. Li and L. Xing, *Progress on problem about quantum Hamming bound for impure
  quantum codes*, [arXiv:0907.3802](https://arxiv.org/abs/0907.3802) (2009).
- [Ra99] E. M. Rains, *Quantum shadow enumerators*, IEEE Trans. Inform. Theory 45 (1999),
  [arXiv:quant-ph/9611001](https://arxiv.org/abs/quant-ph/9611001).
- [OQP A30](https://openquantumproblems.com/p/A30)
- [Su26] Mar Allen P. Sugui,
  [Formal Verification of the All-Radius Binary Quantum Hamming Bound from Weight Enumerators under Rains' Length Bound in Lean 4](https://github.com/mariyaholic/lean-fc-proofs/blob/9a643f2b87f370281c84333e764d6b6edcaa968b/docs/qhb-qubit-certify/qhb-qubit-certify.pdf),
  2026.
-/

@[expose] public section

open scoped BigOperators

namespace Arxiv.«2606.15558»

/-- Volume of the $q$-ary quantum Hamming ball of radius $t$ in length $n$:
$V_q(n, t) = \sum_{j=0}^{t} (q^2 - 1)^j \binom{n}{j}$. -/
def qVolume (q n t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (t + 1), (q ^ 2 - 1) ^ j * Nat.choose n j

/-- Quaternary ($q = 2$) Hamming ball volume $V(n, t) = \sum_{j=0}^{t} 3^j \binom{n}{j}$. -/
def volume (n t : ℕ) : ℕ := qVolume 2 n t

/-- Krawtchouk polynomial $K_j(s; n, q^2)$ for the $q^2$-ary Hamming scheme:
$\sum_{r=0}^{j} (-1)^r (q^2 - 1)^{j - r} \binom{s}{r} \binom{n - s}{j - r}$. -/
def qKrawtchouk (q n s j : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (j + 1),
    (-1 : ℤ) ^ r * ((q ^ 2 - 1 : ℕ) : ℤ) ^ (j - r) *
      (Nat.choose s r : ℤ) * (Nat.choose (n - s) (j - r) : ℤ)

/-- Binary Lloyd polynomial $L_t(n, s) = \sum_{j=0}^{t} K_j(s; n, 4)$. -/
def lloyd (n s t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (t + 1), qKrawtchouk 2 n s j

/-- Normalized Shor–Laflamme quantum weight enumerators $(A_j, B_j)$ of an $((n, K, d))_q$
quantum code satisfying $A_0 = 1$, $0 \le A_i \le B_i$, the distance identity $A_i = B_i$ for
$i < d$, and the inverse MacWilliams transform
$K q^n A_j = \sum_{i=0}^{n} K_j(i; n, q^2) B_i$. -/
structure QWeightEnumerators (q n K d : ℕ) where
  A : ℕ → ℝ
  B : ℕ → ℝ
  atZero : A 0 = 1
  nonneg : ∀ i ≤ n, 0 ≤ A i
  dominates : ∀ i ≤ n, A i ≤ B i
  distance : ∀ i ≤ n, i < d → A i = B i
  macWilliams : ∀ j ≤ n,
    ((K * q ^ n : ℕ) : ℝ) * A j =
      ∑ i ∈ Finset.range (n + 1), (qKrawtchouk q n i j : ℝ) * B i

/-- Rains' shadow length bound hypothesis for a nontrivial binary code ($K > 1$):
every correctable radius $2t < d$ satisfies $6t \le n + 1$. -/
def RainsLengthBound (n K d : ℕ) : Prop :=
  ∀ t : ℕ, 1 < K → 2 * t < d → 6 * t ≤ n + 1

/-- Intersection cardinality of two quaternary Hamming balls of radius $t$ at Hamming
separation $s$ in length $n$. -/
def ballIntersection (n s t : ℕ) : ℕ :=
  if s ≤ n then
    ∑ c ∈ Finset.range (s + 1),
      ∑ b ∈ Finset.range (s - c + 1),
        ∑ k ∈ Finset.range (n - s + 1),
          if b + c + k ≤ t ∧ s - b + k ≤ t then
            Nat.choose s c * 2 ^ c * Nat.choose (s - c) b *
              Nat.choose (n - s) k * 3 ^ k
          else 0
  else 0

/-- At radius $t = 0$, the Hamming ball volume is $1$ for every $q$ and $n$. -/
@[category test, AMS 81 94]
theorem qVolume_zero (q n : ℕ) : qVolume q n 0 = 1 := by
  simp [qVolume]

/- ## Certified binary (qubit, q = 2) theorems -/

set_option linter.style.formal_proof_palomar false in
/-- **All-radius ball-overlap inequality (Zhang–Chen):** for all $n, s, t$ with $6t \le n + 1$,
$V(n, t)\, I(n, s, t) \le L_t(n, s)^2$. See [arxiv/2606.15558] and [Su26]. -/
@[category research solved, AMS 5 81 94,
  formal_proof using lean4 at
    "https://github.com/mariyaholic/lean-fc-proofs/blob/9a643f2b87f370281c84333e764d6b6edcaa968b/lean/qhb-qubit-certify/QhbQubitCertify.lean#L48"]
theorem all_t_overlap (n s t : ℕ) (hlen : 6 * t ≤ n + 1) :
    (volume n t : ℤ) * (ballIntersection n s t : ℤ) ≤ lloyd n s t ^ 2 := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- **Binary quantum Hamming bound (all radii $t$):** every Shor–Laflamme enumerator tuple of a
nontrivial binary quantum code ($K > 1$) obeying Rains' length bound satisfies
$K \sum_{j=0}^{t} 3^j \binom{n}{j} \le 2^n$ whenever $2t < d$. See [arxiv/2606.15558] and [Su26]. -/
@[category research solved, AMS 5 81 94,
  formal_proof using lean4 at
    "https://github.com/mariyaholic/lean-fc-proofs/blob/9a643f2b87f370281c84333e764d6b6edcaa968b/lean/qhb-qubit-certify/QhbQubitCertify.lean#L64"]
theorem qubit_quantum_hamming_bound (n K d t : ℕ)
    (E : QWeightEnumerators 2 n K d) (hK : 1 < K) (hd : 2 * t < d)
    (hrains : RainsLengthBound n K d) :
    K * volume n t ≤ 2 ^ n := by
  sorry

set_option linter.style.formal_proof_palomar false in
/-- **Binary quantum Hamming bound for small radii ($t \le 4$):** holds unconditionally from the
Shor–Laflamme enumerator identities without invoking Rains' shadow length bound. See [Su26]. -/
@[category research solved, AMS 5 81 94,
  formal_proof using lean4 at
    "https://github.com/mariyaholic/lean-fc-proofs/blob/9a643f2b87f370281c84333e764d6b6edcaa968b/lean/qhb-qubit-certify/QhbQubitCertify/SmallRadius.lean#L23"]
theorem qubit_quantum_hamming_bound_t_le_4 (n K d t : ℕ)
    (E : QWeightEnumerators 2 n K d) (hK : 1 < K) (hd : 2 * t < d) (ht : t ≤ 4) :
    K * volume n t ≤ 2 ^ n := by
  sorry

/- ## Open qudit (q ≥ 3) conjecture -/

/-- **Qudit quantum Hamming bound for degenerate quantum codes ($q \ge 3$):**
for every local dimension $q \ge 3$, every nontrivial $q$-ary quantum code $((n, K, d))_q$
($K > 1$) with Shor–Laflamme enumerators (and $2t < d$) satisfies
$K \sum_{j=0}^{t} (q^2 - 1)^j \binom{n}{j} \le q^n$. -/
@[category research open, question, AMS 5 81 94]
theorem qudit_quantum_hamming_bound :
    ∀ (q n K d t : ℕ), 3 ≤ q → 1 < K → 2 * t < d →
      QWeightEnumerators q n K d → K * qVolume q n t ≤ q ^ n := by
  sorry

end Arxiv.«2606.15558»
