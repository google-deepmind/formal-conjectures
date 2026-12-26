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
# Mathoverflow 346842

Is every finite-order matrix in $\mathrm{GL}(n,\mathbb{Z})$ conjugate in
$\mathrm{GL}(n,\mathbb{Z})$ to a matrix whose entries all lie in $\{-1,0,1\}$?

The answer is affirmative for $n \le 4$.

*References:*
- [mathoverflow/346842](https://mathoverflow.net/questions/346842), asked by user
  [*Qfwfq*](https://mathoverflow.net/users/4721/qfwfq).
- Qingjie Yang, *Conjugacy classes of torsion in $\mathrm{GL}_N(\mathbb{Z})$*,
  Electron. J. Linear Algebra 30 (2015), 478–493.
-/

@[expose] public section

namespace Mathoverflow346842

/-- For every $n \ge 1$ and every $A \in \mathrm{GL}(n,\mathbb{Z})$ with $A^k = 1$ for some
$k \ge 1$, is $A$ conjugate in $\mathrm{GL}(n,\mathbb{Z})$ to a matrix with entries in
$\{-1,0,1\}$? -/
@[category research open, question, AMS 11 15 20]
theorem mathoverflow_346842 :
    ∀ n : ℕ, 0 < n → ∀ A : Matrix.GeneralLinearGroup (Fin n) ℤ,
      (∃ k : ℕ, 0 < k ∧ A ^ k = 1) →
        ∃ g : Matrix.GeneralLinearGroup (Fin n) ℤ,
          ∀ i j : Fin n,
            ((g * A * g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
              Matrix (Fin n) (Fin n) ℤ) i j ∈ ({-1, 0, 1} : Set ℤ) := by
  sorry

end Mathoverflow346842
