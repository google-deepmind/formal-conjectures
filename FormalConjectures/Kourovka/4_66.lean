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
# Problem 4.66

by J. Wiegold

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 4.66.
-/

@[expose] public section

namespace Kourovka.«4.66»

/-- The multiplicator (Schur multiplier) $M(G) = H_2(G, \mathbb{Z})$ of a group $G$. -/
noncomputable abbrev multiplicator (G : Type) [Group G] : Type :=
  groupHomology (Rep.trivial ℤ G ℤ) 2

/-- $G$ has a finite presentation with $m$ generators and $r$ defining relations. -/
def HasPresentation (G : Type*) [Group G] (m r : ℕ) : Prop :=
  ∃ R : Fin r → FreeGroup (Fin m), Nonempty (G ≃* PresentedGroup (Set.range R))

/--
Let $G$ be a finite group such that $G = G' \ne 1$ and the multiplicator $M(G) = 1$. Then
$\operatorname{def}(G^n) \to -\infty$ as $n \to \infty$, where $G^n$ is the $n$th direct power
of $G$.

The deficiency is the maximum of $m - r$ over all finite presentations with $m$ generators and
$r$ relations. Thus the conclusion says that, for every integer bound $B$ and all sufficiently
large $n$, every finite presentation of $G^n$ has $m - r \le B$.
-/
@[category research open, AMS 20]
theorem kourovka_4_66 :
    ∀ (G : Type) [Group G], Finite G → commutator G = ⊤ → Nontrivial G →
      Subsingleton (multiplicator G) →
      ∀ B : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ m r : ℕ, HasPresentation (Fin n → G) m r → (m : ℤ) - (r : ℤ) ≤ B := by
  sorry

/-- The group presented by a finite list of relations has that presentation. -/
@[category test, AMS 20]
theorem hasPresentation_presentedGroup (m r : ℕ) (R : Fin r → FreeGroup (Fin m)) :
    HasPresentation (PresentedGroup (Set.range R)) m r :=
  ⟨R, ⟨MulEquiv.refl _⟩⟩

end Kourovka.«4.66»
