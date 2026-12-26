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
public import FormalConjectures.Wikipedia.UnionClosed

/-!
# Mathoverflow 512317

Let $\mathcal{F}$ be a finite union-closed family of finite sets, and let
$U(\mathcal{F})$ be the union of all members of $\mathcal{F}$. For $x\in U(\mathcal{F})$, let
$f_x$ be the number of members of $\mathcal{F}$ containing $x$. The family is separating if for
every two distinct elements of $U(\mathcal{F})$ there is a member containing exactly one of them.

Does there exist such a family satisfying
$$\sum_{x\in U(\mathcal{F})}2^{f_x}<|U(\mathcal{F})|\,2^{|\mathcal{F}|/2}?$$

*References:*
- [mathoverflow/512317](https://mathoverflow.net/questions/512317), asked by user
  [*Fabius Wiesner*](https://mathoverflow.net/users/136218/fabius-wiesner).
- [BrSc15] Henning Bruhn and Oliver Schaudt, *The journey of the union-closed sets conjecture*,
  [arXiv:1309.3297](https://arxiv.org/abs/1309.3297), Section 6.3.
-/

@[expose] public section

namespace Mathoverflow512317

/-- The universe of a finite family of finite sets: the union of all its members. -/
def groundSet (F : Finset (Finset ℕ)) : Finset ℕ :=
  F.biUnion id

/-- The number of members of $F$ containing $x$. -/
def frequency (F : Finset (Finset ℕ)) (x : ℕ) : ℕ :=
  (F.filter fun A ↦ x ∈ A).card

/-- A family is separating if any two distinct elements of its universe are distinguished by
some member of the family. -/
def IsSeparating (F : Finset (Finset ℕ)) : Prop :=
  ∀ x ∈ groundSet F, ∀ y ∈ groundSet F, x ≠ y →
    ∃ A ∈ F, (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A)

/-- Is there a finite separating union-closed family with
$\sum_{x\in U(\mathcal{F})}2^{f_x}<|U(\mathcal{F})|\,2^{|\mathcal{F}|/2}$? -/
@[category research open, question, AMS 5]
theorem mathoverflow_512317 :
    ∃ F : Finset (Finset ℕ), UnionClosed.IsUnionClosed F ∧ IsSeparating F ∧
      (∑ x ∈ groundSet F, (2 : ℝ) ^ frequency F x) <
        ((groundSet F).card : ℝ) * (2 : ℝ) ^ ((F.card : ℝ) / 2) := by
  sorry

/-- The power set of $\{0,1\}$ is a separating union-closed family, and each element has
frequency $2$. -/
@[category test, AMS 5]
theorem mathoverflow_512317.test_powerset :
    let F : Finset (Finset ℕ) := ({0, 1} : Finset ℕ).powerset
    UnionClosed.IsUnionClosed F ∧ IsSeparating F ∧ frequency F 0 = 2 ∧ frequency F 1 = 2 := by
  intro F
  refine ⟨UnionClosed.isUnionClosed_powerset _, ?_⟩
  unfold IsSeparating
  decide

end Mathoverflow512317
