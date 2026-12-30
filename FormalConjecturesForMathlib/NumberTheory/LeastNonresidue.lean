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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.NormNum.Basic

@[expose] public section

/-!
# Least power nonresidues

`Nat.leastNonresidue k p` is the least positive integer which is not a $k$-th power residue
modulo $p$.
-/

namespace Nat

/-- $n_k(p)$: the least positive integer which is not a $k$-th power residue modulo $p$. If every
integer is a $k$-th power residue (for example, for prime $p$, if $\gcd(k, p - 1) = 1$) the value
is $0$. This does not happen for primes $p \equiv 1 \pmod k$ with $k \geq 2$. For $k = 2$, this is
the least positive quadratic nonresidue modulo $p$. -/
noncomputable def leastNonresidue (k p : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod p, x ^ k = (n : ZMod p)}

end Nat

/-- $2$ is the least quadratic nonresidue modulo $3$. -/
theorem Nat.leastNonresidue_two_three : Nat.leastNonresidue 2 3 = 2 := by
  have h2 : 2 ∈ {n : ℕ | 0 < n ∧ ¬ ∃ x : ZMod 3, x ^ 2 = (n : ZMod 3)} :=
    ⟨by norm_num, by decide⟩
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ ?_)
  rintro n ⟨hn, hn'⟩
  by_contra! h
  have h1 : n = 1 := by omega
  subst h1
  exact hn' ⟨1, by decide⟩
