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

public import FormalConjecturesUtil.Attributes.Basic
public import Mathlib

/-!
# Pro-$p$ groups

Pro-$p$ groups and free pro-$p$ groups of finite rank, shared by Kourovka Problems 21.9
and 21.120(b).

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52).
-/

@[expose] public section

namespace ProPGroup

/-- A topological group $G$ is a *pro-$p$ group* if it is compact, Hausdorff, totally disconnected,
and every open normal subgroup of $G$ has index a power of $p$. -/
def IsProPGroup (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  CompactSpace G ∧ T2Space G ∧ TotallyDisconnectedSpace G ∧
    ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ k : ℕ, N.index = p ^ k

/-- A pro-$p$ group $F$ is a *free pro-$p$ group of finite rank $d$* if it satisfies the universal
property of a free pro-$p$ group on $d$ generators. -/
def IsFreeProPGroup (p d : ℕ) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] : Prop :=
  IsProPGroup p F ∧
    ∃ ι : Fin d → F,
      ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H],
        IsProPGroup p H → ∀ f : Fin d → H,
          ∃! φ : F →* H, Continuous φ ∧ ∀ i : Fin d, φ (ι i) = f i

/--
A topological group $F$ is a *free pro-$p$ group of finite rank* if it is a pro-$p$ group and, for
some finite set $X$, there is a map $\iota : X \to F$ with the universal property of a free
pro-$p$ basis: for every finite $p$-group $P$ (with the discrete topology) and every map
$f : X \to P$ there is a unique continuous homomorphism $\varphi : F \to P$ with
$\varphi(\iota(x)) = f(x)$ for all $x \in X$.

The rank is $|X|$. The group is non-abelian exactly when $|X| \geqslant 2$. Requiring $F$ to be
pro-$p$ matters: without it, the product of a free pro-$p$ group with a finite group of order prime
to $p$ would satisfy the finite-target universal property.
-/
def IsFreeProPOfFiniteRank (p : ℕ) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] : Prop :=
  IsProPGroup p F ∧
    ∃ (r : ℕ) (ι : Fin r → F), ∀ (P : Type) (_ : Group P) (_ : TopologicalSpace P),
      DiscreteTopology P → Finite P → IsPGroup p P → ∀ f : Fin r → P,
        ∃! φ : F →ₜ* P, ∀ x, φ (ι x) = f x

end ProPGroup
