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
# MathOverflow 207226

Let $F$ be a free group of countably infinite rank $\aleph_0$ and let $H \le F$ be a subgroup such
that $\langle H \cup \{a\} \rangle = F$ for some $a \in F$. Must there exist an absolute finite
constant $K$ such that every such $H$ admits a free basis $B$ of $F$ and a subset $B_0 \subseteq B$
with $|B_0| \le K$ and $\langle H \cup B_0 \rangle = F$? Can one take $K = 1$?

Both questions have a negative answer: for every integer $K \ge 0$ there exist $H \le F$ and
$a \in F$ with $\langle H \cup \{a\} \rangle = F$ such that even adjoining the full normal closure
of any at-most-$K$ elements of any free basis $B$ of $F$ fails to generate $F$ (having index at
least $5$, via prefix-pinned epimorphisms onto $A_5$). By contrast, $K = 1$ suffices whenever $H$
has finite index in $F$ or is normal in $F$. (As $F^{\mathrm{ab}} \cong \mathbb{Z}^{(\mathbb{N})}$
has rank $\aleph_0$, every free basis of `FreeGroup ℕ` is indexed bijectively by `ℕ`.)

*Reference:*
- [mathoverflow/207226](https://mathoverflow.net/questions/207226)
  Asked by [*Pablo*](https://mathoverflow.net/users/38889/pablo) on May 21, 2015
  (edited May 22, 2015).
-/

@[expose] public section

namespace Mathoverflow207226

set_option linter.style.formal_proof_palomar false in
/--
In the countable-rank free group `FreeGroup ℕ`, there is no finite constant `K` such that every
subgroup `H` satisfying `⟨H ∪ {a}⟩ = ⊤` for some `a` also satisfies `⟨H ∪ B '' B₀⟩ = ⊤` for some
free basis `B` and some finite set `B₀` of size at most `K`. This answers
[mathoverflow/207226](https://mathoverflow.net/questions/207226) in the negative.
-/
@[category research solved, AMS 20, question, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-207226/blob/c422d34b5b4efd5e4e0d4e7548a4f4022912ae6c/Mathoverflow207226.lean#L1666"]
theorem mathoverflow_207226 :
    ¬ ∃ K : ℕ, ∀ H : Subgroup (FreeGroup ℕ),
      (∃ a : FreeGroup ℕ, Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {a}) = ⊤) →
        ∃ (B : FreeGroupBasis ℕ (FreeGroup ℕ)) (B₀ : Finset ℕ),
          B₀.card ≤ K ∧
            Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ B '' (B₀ : Set ℕ)) = ⊤ := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
In particular, one cannot take `K = 1` in
[mathoverflow/207226](https://mathoverflow.net/questions/207226): there exists a subgroup `H` of
`FreeGroup ℕ` with `⟨H ∪ {a}⟩ = ⊤` for some `a` such that `⟨H ∪ {B i}⟩ ≠ ⊤` for every free basis
`B` and every basis element `B i`.
-/
@[category research solved, AMS 20, question, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-207226/blob/c422d34b5b4efd5e4e0d4e7548a4f4022912ae6c/Mathoverflow207226.lean#L1681"]
theorem not_forall_exists_primitive_supplement :
    ¬ ∀ H : Subgroup (FreeGroup ℕ),
      (∃ a : FreeGroup ℕ, Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {a}) = ⊤) →
        ∃ (B : FreeGroupBasis ℕ (FreeGroup ℕ)) (i : ℕ),
          Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {B i}) = ⊤ := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Normal-closure strengthening of the negative answer to
[mathoverflow/207226](https://mathoverflow.net/questions/207226): for every `K : ℕ`, there exist a
subgroup `H` of `FreeGroup ℕ` and an element `a` with `⟨H ∪ {a}⟩ = ⊤` such that for every free
basis `B` and every `B₀ : Finset ℕ` with `B₀.card ≤ K`, even adjoining the full normal closure of
`B '' B₀` fails to generate `FreeGroup ℕ`.
-/
@[category research solved, AMS 20, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-207226/blob/c422d34b5b4efd5e4e0d4e7548a4f4022912ae6c/Mathoverflow207226.lean#L1490"]
theorem exists_subgroup_no_bounded_basis_normalClosure (K : ℕ) :
    ∃ (H : Subgroup (FreeGroup ℕ)) (a : FreeGroup ℕ),
      Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {a}) = ⊤ ∧
      ∀ (B : FreeGroupBasis ℕ (FreeGroup ℕ)) (B₀ : Finset ℕ),
        B₀.card ≤ K →
        Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪
          (Subgroup.normalClosure (B '' (B₀ : Set ℕ)) : Set (FreeGroup ℕ))) ≠ ⊤ := by
  sorry

end Mathoverflow207226

end
