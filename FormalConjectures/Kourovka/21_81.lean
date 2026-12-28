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
# Conjecture 21.81

by A. Lubotzky

The conjecture is due to J. Wiegold. See also Problem 21.82 of the notebook, Lubotzky's
conjecture on finite simple characteristic quotients of the free group $F_n$.

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v51), Problem 21.81.

- [NN51] B. H. Neumann and H. Neumann, *Zwei Klassen charakteristischer Untergruppen und ihre
  Faktorgruppen*, Math. Nachr., 4 (1951), 106–125.
- [CLT23] W. Y. Chen, A. Lubotzky and Pham Huu Tiep, *Finite simple characteristic quotients of
  the free group of rank 2*, [arXiv:2308.14302](https://arxiv.org/abs/2308.14302)
-/

@[expose] public section

namespace Kourovka.«21.81»

/--
The set $\mathcal{N}_n(\Gamma)$ of normal subgroups $N$ of the free group $F_n$ of rank $n$
such that $F_n / N$ is isomorphic to $\Gamma$.

A subgroup is the kernel of a surjective homomorphism to $\Gamma$ exactly when it is normal
and its quotient is isomorphic to $\Gamma$.
-/
def NormalSubgroupsWithQuotient (n : ℕ) (Γ : Type*) [Group Γ] :
    Set (Subgroup (FreeGroup (Fin n))) :=
  {N | ∃ f : FreeGroup (Fin n) →* Γ, Function.Surjective f ∧ f.ker = N}

/--
Let $\Gamma$ be a finite simple group and let $\mathcal{N}_{n}(\Gamma)$ denote the set of normal
subgroups of the free group $F_{n}$ of rank $n$ whose quotient is isomorphic to $\Gamma$.
Conjecture: $\mathrm{Aut}(F_{n})$ acts transitively on $\mathcal{N}_{n}(\Gamma)$ for
$n \geqslant 3$.

The notebook does not say that $\Gamma$ is non-abelian, so the statement allows cyclic
groups of prime order. For these groups the conjecture is true by a direct argument.
-/
@[category research open, AMS 20]
theorem kourovka_21_81 :
    ∀ (Γ : Type) (_ : Group Γ), Finite Γ → IsSimpleGroup Γ →
      ∀ n : ℕ, 3 ≤ n →
        ∀ N₁ ∈ NormalSubgroupsWithQuotient n Γ, ∀ N₂ ∈ NormalSubgroupsWithQuotient n Γ,
          ∃ φ : MulAut (FreeGroup (Fin n)), N₁.map φ.toMonoidHom = N₂ := by
  sorry

/--
The conjecture fails for $n = 2$ [NN51]. For $\Gamma = A_5$, the group
$\mathrm{Aut}(F_2)$ acts on $\mathcal{N}_2(A_5)$ with two orbits, as recalled in [CLT23].
-/
@[category research solved, AMS 20, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000086"]
theorem kourovka_21_81.variants.rank_two :
    ∃ N₁ ∈ NormalSubgroupsWithQuotient 2 (alternatingGroup (Fin 5)),
      ∃ N₂ ∈ NormalSubgroupsWithQuotient 2 (alternatingGroup (Fin 5)),
        ∀ φ : MulAut (FreeGroup (Fin 2)), N₁.map φ.toMonoidHom ≠ N₂ := by
  sorry

end Kourovka.«21.81»
