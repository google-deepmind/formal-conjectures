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
# Problem 18.114

by P. Schmid

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.114.
-/

@[expose] public section

namespace Kourovka.«18.114»

/-- A subgroup $G \leqslant GL(V)$ is *irreducible* if the only $G$-invariant subspaces of $V$
are $\{0\}$ and $V$. -/
def IsIrreducibleLinearGroup {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (G : Subgroup (V ≃ₗ[F] V)) : Prop :=
  ∀ W : Submodule F V, (∀ g ∈ G, ∀ v ∈ W, g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- The natural action of $GL(V)$ on the additive group of $V$, written multiplicatively. -/
def naturalAction {F V : Type} [Field F] [AddCommGroup V] [Module F V] :
    (V ≃ₗ[F] V) →* MulAut (Multiplicative V) :=
  (MulAutMultiplicative V).symm.toMonoidHom.comp
    { toFun := fun g => (Multiplicative.ofAdd g.toAddEquiv)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

/-- The action of a subgroup $G \leqslant GL(V)$ on the additive group of $V$. -/
def subgroupAction {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (G : Subgroup (V ≃ₗ[F] V)) : G →* MulAut (Multiplicative V) :=
  naturalAction.comp G.subtype

/-- The semidirect product $V \rtimes G$ for $G \leqslant GL(V)$. -/
abbrev Semidirect {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (G : Subgroup (V ≃ₗ[F] V)) : Type :=
  Multiplicative V ⋊[subgroupAction G] G

/--
Does there exist an irreducible $5'$-subgroup $G$ of $GL(V)$ for some finite $\mathbb{F}_5$-space
$V$ such that the number of conjugacy classes of the semidirect product $VG$ is equal to $|V|$
but $G$ is not cyclic?

Such a subgroup exists if $5$ is replaced by $p = 2, 3$ but does not exist for primes $p > 5$
(J. Group Theory, 14 (2011), 175--199). A $5'$-subgroup is a subgroup whose order is not
divisible by $5$.

The answer is negative. Schmid's 2018 paper states just after the corollary on p. 1074 that equality
$k(GV) = |V|$ forces $G$ to be abelian at $p = 5$, and a finite abelian subgroup acting irreducibly
on $V$ is cyclic. [Schmid, *Finite groups satisfying character degree
congruences*](https://doi.org/10.1515/jgth-2018-0019). The statement is recorded here in negated
form.
-/
@[category research solved, question, AMS 20]
theorem kourovka_18_114 :
    ¬ (∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : Nat.card F = 5)
        (V : Type) (_ : AddCommGroup V) (_ : Module F V) (_ : Finite V)
        (G : Subgroup (V ≃ₗ[F] V)),
        IsIrreducibleLinearGroup G ∧ ¬ 5 ∣ Nat.card G ∧
        Nat.card (ConjClasses (Semidirect G)) = Nat.card V ∧ ¬ IsCyclic G) := by
  sorry

end Kourovka.«18.114»
