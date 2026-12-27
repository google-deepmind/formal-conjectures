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
# Mathoverflow 479037: An algorithm for the diagonal of coefficients related to Schroeder numbers

The question proposes an in-place algorithm computing the main diagonal of a recursively defined
table $T_q(n,k)$. Here $q$ is the indeterminate of the field of rational functions
$\mathbb Q(q)$, so the computation is symbolic.

*References:*
- [mathoverflow/479037](https://mathoverflow.net/questions/479037).
-/

@[expose] public section

namespace Mathoverflow479037

/-- The field $\mathbb Q(q)$ of rational functions. -/
abbrev K := RatFunc ℚ

/-- The indeterminate $q\in\mathbb Q(q)$. -/
noncomputable def q : K := RatFunc.X

/-- The table with $T_q(n,k)=1$ if $n=0$ or $k=0$,
$T_q(n,n)=qT_q(n-1,n-1)+T_q(n,n-1)$ for $n>0$, and
$T_q(n,k)=T_q(n,k-1)+T_q(n-1,k)+T_q(n-1,k-1)$ otherwise. -/
noncomputable def T (n k : ℕ) : K :=
  if n = 0 ∨ k = 0 then 1
  else if n = k then q * T (n - 1) (n - 1) + T n (n - 1)
  else T n (k - 1) + T (n - 1) k + T (n - 1) (k - 1)
termination_by n + k
decreasing_by all_goals omega

/-- The in-place update $\nu_j:=\frac1q\nu_{j+(j-i)\bmod 2}+\nu_{j-1}$. -/
noncomputable def update (i j : ℕ) (v : ℕ → K) : ℕ → K :=
  Function.update v j (q⁻¹ * v (j + (j - i) % 2) + v (j - 1))

/-- The state $(\nu,t)$ after the whole algorithm for a given $m$. Initially $\nu_i=1$ and
$t_i=[i=1]$. For $i=1,\ldots,m-1$, the update is applied successively for
$j=i+1,\ldots,2m-i$, and then $t_{i+1}=q^i\nu_{i+1}$. Indices start at $1$; index $0$ is unused. -/
noncomputable def run (m : ℕ) : (ℕ → K) × (ℕ → K) :=
  (List.range' 1 (m - 1)).foldl
    (fun s i =>
      let v := (List.range' (i + 1) (2 * m - 2 * i)).foldl (fun w j => update i j w) s.1
      (v, Function.update s.2 (i + 1) (q ^ i * v (i + 1))))
    (fun _ => 1, fun n => if n = 1 then 1 else 0)

/-- After the whole transformation, $t_n=T_q(n-1,n-1)$ for every $1\le n\le m$. -/
@[category research open, AMS 5 11 68]
theorem mathoverflow_479037 :
    ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, 1 ≤ n → n ≤ m →
      (run m).2 n = T (n - 1) (n - 1) := by
  sorry

end Mathoverflow479037
