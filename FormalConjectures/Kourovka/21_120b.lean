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
# Kourovka Notebook Problem 21.120(b)

by D. Segal

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.120(b).

- [NTS21] A. Nies, K. Tent, and D. Segal, *Finite axiomatizability for profinite groups*,
  Proc. London Math. Soc. (3) 123 (2021), 597–635.
- [Se25] D. Segal, *On some relatively free pro-$p$ groups*,
  [arXiv:2505.04816](https://arxiv.org/abs/2505.04816) (2025).
-/

@[expose] public section

namespace Kourovka.«21.120b»

/-- The first-order language of group theory, with one nullary symbol (identity), one unary
symbol (inverse), and one binary symbol (multiplication). -/
def groupLanguage : FirstOrder.Language where
  Functions
    | 0 => Unit
    | 1 => Unit
    | 2 => Unit
    | _ + 3 => Empty
  Relations _ := Empty

/-- The canonical first-order structure of a group $G$ in the language of group theory. -/
@[instance_reducible]
def groupStructure (G : Type*) [Group G] : groupLanguage.Structure G where
  funMap {n} f x := match n, f with
    | 0, () => 1
    | 1, () => (x 0)⁻¹
    | 2, () => x 0 * x 1
    | _ + 3, f => Empty.elim f
  RelMap {_} r _ := Empty.elim r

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

/-- A pro-$p$ group $F$ is *finitely axiomatizable* in the class of all pro-$p$ groups if it is
determined up to isomorphism among pro-$p$ groups by a single sentence in the first-order
language of group theory. -/
def IsFinitelyAxiomatizableProP (p : ℕ) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] : Prop :=
  ∃ φ : groupLanguage.Sentence,
    ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H],
      IsProPGroup p H →
        (@FirstOrder.Language.Sentence.Realize groupLanguage H (groupStructure H) φ ↔
          Nonempty (H ≃* F))

/--
Is every finitely generated free pro-$p$ group finitely axiomatizable in the class of all
pro-$p$ groups?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_120b :
    ∀ (p : ℕ), p.Prime → ∀ (d : ℕ) (F : Type) [Group F] [TopologicalSpace F]
      [IsTopologicalGroup F],
        IsFreeProPGroup p d F → IsFinitelyAxiomatizableProP p F := by
  sorry

end Kourovka.«21.120b»
