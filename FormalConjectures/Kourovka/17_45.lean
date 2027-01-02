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
# Problem 17.45

by E. P. Vdovin, D. O. Revin

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.45.
- E. P. Vdovin and D. O. Revin, *On the pronormality of Hall subgroups*,
  [arXiv:1302.0933](https://arxiv.org/abs/1302.0933).
-/

@[expose] public section

namespace Kourovka.«17.45»

/-- A subgroup of a finite group is a *Hall subgroup* if its order and its index are coprime. -/
def IsHall {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  Nat.Coprime (Nat.card H) H.index

/--
A finite group $H$ has a *Sylow tower* if it has a normal series
$1 = S_0 \trianglelefteq S_1 \trianglelefteq \cdots \trianglelefteq S_k = H$
whose factors have the orders of the Sylow $p_i$-subgroups of $H$, where $p_1, \ldots, p_k$
are the distinct prime divisors of $|H|$.
-/
def HasSylowTower (H : Type*) [Group H] : Prop :=
  ∃ k : ℕ, ∃ S : Fin (k + 1) → Subgroup H, ∃ p : Fin k → ℕ,
    S 0 = ⊥ ∧ S (Fin.last k) = ⊤ ∧ (∀ i, (S i).Normal) ∧
    Function.Injective p ∧ Set.range p = ((Nat.card H).primeFactors : Set ℕ) ∧
      ∀ i : Fin k, S i.castSucc ≤ S i.succ ∧
        ∃ _ : ((S i.castSucc).subgroupOf (S i.succ)).Normal,
          Nat.card ((S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) =
            p i ^ (Nat.card H).factorization (p i)

/--
$H$ is *strongly pronormal* in $G$ if, for every $L \leqslant H$ and every $g \in G$, the
conjugate $L^g$ is conjugate to a subgroup of $H$ by an element of $\langle H, L^g \rangle$.
-/
def IsStronglyPronormal {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ L : Subgroup G, L ≤ H → ∀ g : G,
    let Lg := L.map (MulAut.conj g).toMonoidHom
    ∃ x ∈ H ⊔ Lg, Lg.map (MulAut.conj x).toMonoidHom ≤ H

/--
In a finite group, is every Hall subgroup that has a Sylow tower strongly pronormal?

Hall subgroups with a Sylow tower are known to be pronormal.

The answer is negative. The [published
counterexample](https://nilradical.ai/notes/kourovka-17-45c/) gives a Hall subgroup of
$\mathrm{GL}_6(23)$ with a normal Sylow $11$-subgroup of order $11^6$ and quotient of order $5$,
hence with a Sylow tower, together with a subgroup $L \leqslant H$ and an element $g$ for which no
element of $\langle H, L^g \rangle$ conjugates $L^g$ into $H$. The statement is recorded here in
negated form.
-/
@[category research solved, question, AMS 20]
theorem kourovka_17_45 :
    ¬ (∀ (G : Type) (_ : Group G), Finite G → ∀ H : Subgroup G,
        IsHall H → HasSylowTower H → IsStronglyPronormal H ) := by
  sorry

/-- The whole group is strongly pronormal. -/
@[category test, AMS 20]
theorem stronglyPronormal_top (G : Type*) [Group G] :
    IsStronglyPronormal (⊤ : Subgroup G) := by
  intro L _ g
  exact ⟨1, Subgroup.one_mem _, le_top⟩

end Kourovka.«17.45»
