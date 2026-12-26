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
# Mathoverflow 509248: Row polynomials counting non-squashing partitions

Let $T(n,k)$ (OEIS A089177) be the number of non-squashing partitions of $n$ into $k$ parts,
and let $R_n(x)=\sum_k T(n,k)x^k$. These satisfy $R_0=1$, $R_1=x+1$, and
$R_n(x)=R_{n-1}(x)+xR_{\lfloor n/2\rfloor}(x)$. For $\ell(n)=\lfloor\log_2 n\rfloor$, define
$Q_n(x)=\sum_{k=0}^{\ell(n)+1}T(n,k)x^{\ell(n)-k+1}$. The file states two conjectured identities
for $Q_n$, the first involving the triangle $M(n,k)$ of OEIS A078121.

*References:*
- [mathoverflow/509248](https://mathoverflow.net/questions/509248).
- Asked by *user587997*.
- [OEIS A089177](https://oeis.org/A089177).
- [OEIS A078121](https://oeis.org/A078121).
-/

@[expose] public section

namespace Mathoverflow509248

open Polynomial

/-- The row polynomials $R_n(x)$ of the non-squashing partition triangle A089177. -/
noncomputable def R : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X + 1
  | n + 2 => R (n + 1) + X * R ((n + 2) / 2)

/-- The reversed row polynomial
$Q_n(x)=\sum_{k=0}^{\ell(n)+1}T(n,k)x^{\ell(n)-k+1}$, for $n\ge1$. -/
noncomputable def Q (n : ℕ) : ℤ[X] :=
  reflect (Nat.log 2 n + 1) (R n)

/-- The triangle $M(n,k)$ of OEIS A078121:
$M(n,k)=1$ if $k=0$ or $n=k$, and otherwise
$M(n,k)=\sum_{i=k-1}^{n-1}M(n-1,i)M(i,k-1)$. -/
def M (n k : ℕ) : ℕ :=
  if k = 0 ∨ n = k then 1
  else ∑ i : Fin n, if k - 1 ≤ i.val then M (n - 1) i.val * M i.val (k - 1) else 0
termination_by n
decreasing_by all_goals omega

/-- The two conjectured identities: $Q_{2^n}(x)=\sum_{k=0}^{n+1}M(n+1,k)x^k$ for every
$n\ge0$, and
$$Q_n(x)=\sum_{k=0}^{\ell(n-2^{\ell(n)})+1}T(n-2^{\ell(n)},k)Q_{2^{\ell(n)-k}}(x)$$
for every $n\ge1$. -/
@[category research open, AMS 5 11]
theorem mathoverflow_509248 :
    (∀ n : ℕ, Q (2 ^ n) =
      ∑ k ∈ Finset.range (n + 2), C (M (n + 1) k : ℤ) * X ^ k) ∧
    (∀ n : ℕ, 1 ≤ n →
      let m := n - 2 ^ Nat.log 2 n
      Q n = ∑ k ∈ Finset.range ((if m = 0 then 1 else Nat.log 2 m + 2)),
        C ((R m).coeff k) * Q (2 ^ (Nat.log 2 n - k))) := by
  sorry

end Mathoverflow509248
