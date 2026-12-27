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
# Mathoverflow 212368: An algebraic strengthening of the saturation conjecture

The saturation conjecture, proved by Knutson and Tao, says that
$c^{n\lambda}_{n\mu, n\nu} \neq 0$ implies $c^\lambda_{\mu, \nu} \neq 0$, where $c$ denotes a
Littlewood-Richardson coefficient.

Let $\mathfrak{o}$ be a discrete valuation ring with finite residue field, and let
$\mathfrak{p}$ be its maximal ideal. A finite $\mathfrak{o}$-module $M$ is isomorphic to
$\bigoplus_i \mathfrak{o}/\mathfrak{p}^{\lambda_i}$ for a unique partition $\lambda$, called the
type of $M$. By a theorem of Philip Hall, $M$ of type $\lambda$ has a submodule of type $\mu$
and cotype $\nu$ if and only if $c^\lambda_{\mu\nu} \neq 0$.

Suppose $M$ has type $n\lambda$ and $N \subseteq M$ has type $n\mu$ and cotype $n\nu$. Is there
a submodule $L$ of $M$ of type $\lambda$ such that $L \cap N$ has type $\mu$ and has cotype
$\nu$ in $L$?

*References:*
- [mathoverflow/212368](https://mathoverflow.net/questions/212368)
-/

@[expose] public section

namespace Mathoverflow212368

/-- The finite $\mathfrak{o}$-module $M$ has type $\lambda$ with respect to a uniformizer
$\varpi$: $M \cong \bigoplus_i \mathfrak{o} / (\varpi^{\lambda_i})$. -/

def HasType (𝔬 : Type*) [CommRing 𝔬] (M : Type*) [AddCommGroup M] [Module 𝔬 M]
    (ϖ : 𝔬) (lam : List ℕ) : Prop :=
  Nonempty (M ≃ₗ[𝔬] ((i : Fin lam.length) → 𝔬 ⧸ Ideal.span {ϖ ^ lam.get i}))

/-- The partition $n\lambda$, with each part of $\lambda$ multiplied by $n$. -/
def scale (n : ℕ) (lam : List ℕ) : List ℕ :=
  lam.map (n * ·)

/--
Let $\mathfrak{o}$ be a discrete valuation ring with finite residue field. Suppose the finite
$\mathfrak{o}$-module $M$ has type $n\lambda$, and the submodule $N$ has type $n\mu$ and cotype
$n\nu$. Is there a submodule $L$ of $M$ of type $\lambda$ such that $L \cap N$ has type $\mu$
and cotype $\nu$ in $L$?
-/
@[category research open, question, AMS 5]
theorem mathoverflow_212368 :
    ∀ (𝔬 : Type) [CommRing 𝔬] [IsPrincipalIdealRing 𝔬] [IsLocalRing 𝔬],
      Finite (IsLocalRing.ResidueField 𝔬) → IsDomain 𝔬 → IsLocalRing.maximalIdeal 𝔬 ≠ ⊥ →
      ∀ ϖ : 𝔬, IsLocalRing.maximalIdeal 𝔬 = Ideal.span {ϖ} →
      ∀ n : ℕ, 1 ≤ n →
      ∀ lam mu nu : List ℕ,
      ∀ (M : Type) [AddCommGroup M] [Module 𝔬 M] [Finite M],
        HasType 𝔬 M ϖ (scale n lam) →
        ∀ N : Submodule 𝔬 M,
          HasType 𝔬 N ϖ (scale n mu) →
          HasType 𝔬 (M ⧸ N) ϖ (scale n nu) →
          ∃ L : Submodule 𝔬 M,
            HasType 𝔬 (↥L) ϖ lam ∧
            HasType 𝔬 (↥(L ⊓ N)) ϖ mu ∧
            HasType 𝔬 (↥L ⧸ N.submoduleOf L) ϖ nu := by
  sorry

end Mathoverflow212368
