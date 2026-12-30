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
# Conjecture 21.78

by P. Kropholler

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.78.
-/

@[expose] public section

namespace Kourovka.«21.78»

open scoped BigOperators

/-- A compact, Hausdorff, totally disconnected topological group is a pro-$p$ group if
every open normal subgroup has index a power of $p$. -/
def IsProPGroup (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop :=
  ∀ (U : Subgroup G), IsOpen (U : Set G) → U.Normal → ∃ k : ℕ, U.index = p ^ k

/-- Continuous inhomogeneous $n$-cochains on $G$ with coefficients in $\mathbb{F}_p$,
modeled as locally constant maps $G^n \to \mathbb{Z}/p\mathbb{Z}$. -/
abbrev Cochain (p : ℕ) (G : Type) [TopologicalSpace G] (n : ℕ) : Type :=
  LocallyConstant (Fin n → G) (ZMod p)

/-- The $i$-th face map $G^{n+1} \to G^n$ multiplying coordinates $i$ and $i+1$. -/
def faceMul {G : Type} [Group G] {n : ℕ} (i : Fin n) (g : Fin (n + 1) → G) : Fin n → G :=
  fun j =>
    if j < i then g j.castSucc
    else if j = i then g i.castSucc * g i.succ
    else g j.succ

/-- Pullback of a locally constant cochain along a continuous map. -/
def pullCochain {p : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : LocallyConstant Y (ZMod p)) (φ : X → Y) (hφ : Continuous φ) :
    LocallyConstant X (ZMod p) :=
  ⟨f ∘ φ, f.isLocallyConstant.comp_continuous hφ⟩

/-- The continuous inhomogeneous coboundary operator
$d^n : C^n(G, \mathbb{F}_p) \to C^{n+1}(G, \mathbb{F}_p)$ for the trivial $G$-action. -/
def coboundary (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) :
    Cochain p G n →ₗ[ZMod p] Cochain p G (n + 1) where
  toFun f :=
    let hSucc : Continuous (fun (g : Fin (n + 1) → G) (i : Fin n) => g i.succ) :=
      continuous_pi fun i => continuous_apply i.succ
    let hCast : Continuous (fun (g : Fin (n + 1) → G) (i : Fin n) => g i.castSucc) :=
      continuous_pi fun i => continuous_apply i.castSucc
    let hFace : ∀ i : Fin n, Continuous (faceMul (G := G) i) := fun i => by
      refine continuous_pi fun j => ?_
      dsimp [faceMul]
      split_ifs
      · exact continuous_apply j.castSucc
      · exact (continuous_apply i.castSucc).mul (continuous_apply i.succ)
      · exact continuous_apply j.succ
    pullCochain f (fun g i => g i.succ) hSucc +
      ∑ i : Fin n,
        ((-1 : ZMod p) ^ (i.val + 1)) • pullCochain f (faceMul i) (hFace i) +
      ((-1 : ZMod p) ^ (n + 1)) • pullCochain f (fun g i => g i.castSucc) hCast
  map_add' f₁ f₂ := by
    ext g
    have hsum : ∀ (s : Finset (Fin n)) (F : Fin n → Cochain p G (n + 1)),
        (∑ i ∈ s, F i) g = ∑ i ∈ s, F i g := fun s F => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    simp only [LocallyConstant.coe_add, LocallyConstant.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hsum, pullCochain, LocallyConstant.coe_mk,
      Function.comp_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    ext g
    have hsum : ∀ (s : Finset (Fin n)) (F : Fin n → Cochain p G (n + 1)),
        (∑ i ∈ s, F i) g = ∑ i ∈ s, F i g := fun s F => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    simp only [LocallyConstant.coe_add, LocallyConstant.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hsum, pullCochain, LocallyConstant.coe_mk,
      Function.comp_apply, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · ring

/-- The $n$-th continuous cohomology group $H^n(G, \mathbb{F}_p)$ of a pro-$p$ group $G$
with trivial coefficients in $\mathbb{F}_p$. -/
def ContCohomology (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : ℕ → Type
  | 0 => LinearMap.ker (coboundary p G 0)
  | n + 1 =>
      LinearMap.ker (coboundary p G (n + 1)) ⧸
        (LinearMap.range (coboundary p G n)).comap
          (LinearMap.ker (coboundary p G (n + 1))).subtype

/-- The cup product on continuous inhomogeneous cochains
$C^m(G, \mathbb{F}_p) \times C^n(G, \mathbb{F}_p) \to C^{m+n}(G, \mathbb{F}_p)$. -/
def cupProd (p : ℕ) (G : Type) [TopologicalSpace G] {m n : ℕ}
    (f : Cochain p G m) (h : Cochain p G n) : Cochain p G (m + n) :=
  pullCochain f (fun g i => g (Fin.castAdd n i))
      (continuous_pi fun _ => continuous_apply _) *
    pullCochain h (fun g j => g (Fin.natAdd m j))
      (continuous_pi fun _ => continuous_apply _)

/-- The graded $\mathbb{F}_p$-subalgebra of continuous cochains generated (modulo
coboundaries) by a finite family of homogeneous cocycles. -/
inductive InGeneratedSubring (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {k : ℕ} (deg : Fin k → ℕ)
    (gen : ∀ i : Fin k, Cochain p G (deg i)) : ∀ n : ℕ, Cochain p G n → Prop
  | of_scalar (c : ZMod p) :
      InGeneratedSubring p G deg gen 0 (LocallyConstant.const _ c)
  | of_gen (i : Fin k) :
      InGeneratedSubring p G deg gen (deg i) (gen i)
  | add {n : ℕ} {f g : Cochain p G n} :
      InGeneratedSubring p G deg gen n f →
      InGeneratedSubring p G deg gen n g →
      InGeneratedSubring p G deg gen n (f + g)
  | smul {n : ℕ} (c : ZMod p) {f : Cochain p G n} :
      InGeneratedSubring p G deg gen n f →
      InGeneratedSubring p G deg gen n (c • f)
  | cup {m n : ℕ} {f : Cochain p G m} {g : Cochain p G n} :
      InGeneratedSubring p G deg gen m f →
      InGeneratedSubring p G deg gen n g →
      InGeneratedSubring p G deg gen (m + n) (cupProd p G f g)
  | of_coboundary {n : ℕ} (b : Cochain p G n) :
      InGeneratedSubring p G deg gen (n + 1) (coboundary p G n b)

/-- The continuous cohomology ring $H^*(G, \mathbb{F}_p)$ is finitely generated as an
$\mathbb{F}_p$-algebra if finitely many homogeneous cocycles generate every cocycle
modulo coboundaries under cup products and $\mathbb{F}_p$-linear combinations. -/
def IsFinitelyGeneratedCohomologyRing (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop :=
  ∃ (k : ℕ) (deg : Fin k → ℕ)
    (gen : ∀ i : Fin k, LinearMap.ker (coboundary p G (deg i))),
    ∀ (n : ℕ) (z : LinearMap.ker (coboundary p G n)),
      InGeneratedSubring p G deg (fun i => (gen i).val) n z.val

/--
Let $p$ be a prime and let $G$ be a pro-$p$ group. Suppose that all of the (continuous
Galois) cohomology groups $H^n(G, \mathbb{F}_p)$ of $G$ with coefficients in the field
of $p$ elements are finite. Does it necessarily follow that the cohomology ring
$H^*(G, \mathbb{F}_p)$ is finitely generated?

The answer is known to be yes if $G$ is abelian-by-($p$-adic analytic) (J. King, 1999).
-/
@[category research open, question, AMS 12 20]
theorem kourovka_21_78 :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G]
      [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
      [TotallyDisconnectedSpace G],
      IsProPGroup p G →
      (∀ n : ℕ, Finite (ContCohomology p G n)) →
      IsFinitelyGeneratedCohomologyRing p G := by
  sorry

end Kourovka.«21.78»
