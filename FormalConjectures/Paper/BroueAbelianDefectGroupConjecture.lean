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
# Broué's abelian defect group conjecture (modular formulation)

Let $k$ be an algebraically closed field of characteristic $p$ and let $b$ be a block idempotent of
$k[G]$ with defect group $D$. Write $b_D$ for the Brauer correspondent of $b$ in $k[N_G(D)]$.
The modular formulation of Broué's abelian defect group conjecture asserts that if $D$ is abelian,
then the block algebras $k[G]b$ and $k[N_G(D)]b_D$ are derived equivalent (i.e., their derived
categories of modules are equivalent as triangulated categories).

Broué's original question [Bro90, §3 and Question 6.2] was formulated over a complete discrete
valuation ring $\mathcal{O}$; the modular version over an algebraically closed field $k$ of
characteristic $p$ stated here is [AKO11, Conjecture 5.48, p. 296]. For finite-dimensional algebras
over a field, a triangulated equivalence between the unbounded derived categories of all modules
$D(\mathrm{Mod}\text{-}A) \simeq D(\mathrm{Mod}\text{-}B)$ is equivalent to a triangulated
equivalence between the bounded derived categories of finitely generated modules
$D^b(\mathrm{mod}\text{-}A) \simeq D^b(\mathrm{mod}\text{-}B)$ (see [Ric89, Theorem 6.4] and
[Lin18, Theorem 6.3.5]).

The conjecture is known for cyclic defect groups, for $p$-solvable groups, for symmetric groups,
and for several families of $2$-blocks, including principal blocks with Klein four defect groups.
It remains open in general.

*References:*
- [AKO11] M. Aschbacher, R. Kessar, and B. Oliver, *Fusion Systems in Algebra and Topology*,
  London Math. Soc. Lecture Note Ser. **391**, Cambridge University Press, 2011, Conjecture 5.48,
  p. 296. https://www.math.univ-paris13.fr/~bobol/ako.pdf#page=296
- [Bro90] M. Broué, *Isométries parfaites, types de blocs, catégories dérivées*, Astérisque
  **181–182** (1990), 61–92. https://numdam.org/item/AST_1990__181-182__61_0/
- [Ric89] J. Rickard, *Morita theory for derived categories*, J. London Math. Soc. **39** (1989),
  436–456.
- [CR08] J. Chuang and R. Rouquier, *Derived equivalences for symmetric groups and
  $\mathfrak{sl}_2$-categorification*, Ann. of Math. **167** (2008), 245–298.
- [Lin18] M. Linckelmann, *The Block Theory of Finite Group Algebras*, Cambridge University Press,
  2018.

*AMS classification:* 20C20, 18G80.
-/

@[expose] public section

open CategoryTheory

namespace BroueAbelianDefectGroupConjecture

/-- Conjugation of a group-algebra element by $g$. -/
noncomputable def conjAlg {k G : Type} [CommRing k] [Group G] (g : G)
    (x : MonoidAlgebra k G) : MonoidAlgebra k G :=
  MonoidAlgebra.mapDomain (MulAut.conj g) x

/-- The element is fixed by conjugation by every element of $D$. -/
def IsFixedBy {k G : Type} [CommRing k] [Group G] (D : Subgroup G)
    (x : MonoidAlgebra k G) : Prop :=
  ∀ d ∈ D, conjAlg (k := k) d x = x

open Classical in
/-- The Brauer image, keeping only coefficients on the centralizer of $D$. -/
noncomputable def brauerImage {k G : Type} [CommRing k] [Group G] [Fintype G]
    (D : Subgroup G) (x : MonoidAlgebra k G) : MonoidAlgebra k G :=
  ∑ g ∈ Finset.univ.filter (fun g : G => g ∈ Subgroup.centralizer (D : Set G)),
    MonoidAlgebra.single g (x.coeff g)

/-- A block idempotent is a nonzero central primitive idempotent. -/
def IsBlockIdempotent {k G : Type} [Field k] [Group G] (b : MonoidAlgebra k G) : Prop :=
  b ∈ Subalgebra.center k (MonoidAlgebra k G) ∧ IsIdempotentElem b ∧ b ≠ 0 ∧
    ∀ e ∈ Subalgebra.center k (MonoidAlgebra k G), IsIdempotentElem e → e * b = e →
      e = 0 ∨ e = b

/-- A defect group is a maximal $p$-subgroup whose Brauer image of the block idempotent is
nonzero. -/
def IsDefectGroupOf {k G : Type} [Field k] [Group G] [Fintype G]
    (p : ℕ) (b : MonoidAlgebra k G) (D : Subgroup G) : Prop :=
  IsPGroup p D ∧ IsFixedBy D b ∧ brauerImage D b ≠ 0 ∧
    ∀ Q : Subgroup G, D < Q → IsPGroup p Q → brauerImage Q b = 0

/-- The Brauer correspondent of $b$ in the normalizer of $D$. -/
def IsBrauerCorrespondent {k G : Type} [Field k] [Group G] [Fintype G]
    (b : MonoidAlgebra k G) (D : Subgroup G)
    (bD : MonoidAlgebra k (Subgroup.normalizer (D : Set G))) : Prop :=
  IsBlockIdempotent bD ∧
    ∀ c : Subgroup.centralizer (D : Set G),
      bD.coeff ⟨c.1, Subgroup.centralizer_le_normalizer (D : Set G) c.2⟩ = b.coeff c.1

/-- The corner algebra of an idempotent, with its $k$-algebra structure. -/
noncomputable instance cornerAlgebra {k R : Type} [CommSemiring k] [Ring R] [Algebra k R]
    {e : R} (he : IsIdempotentElem e) : Algebra k he.Corner where
  smul c x := ⟨c • x.1, by
    obtain ⟨r, hr⟩ := x.2
    refine ⟨c • r, ?_⟩
    change e * (c • r) * e = c • x.1
    rw [← hr]
    simp [Algebra.smul_def, mul_assoc, Algebra.commutes]⟩
  algebraMap :=
    { toFun := fun c => ⟨algebraMap k R c * e, ⟨algebraMap k R c, by
          change e * algebraMap k R c * e = algebraMap k R c * e
          rw [← Algebra.commutes, mul_assoc, he.eq]⟩⟩
      map_one' := by
        apply Subtype.ext
        change algebraMap k R 1 * e = e
        simp
      map_mul' := by
        intro a b
        apply Subtype.ext
        change algebraMap k R (a * b) * e =
          (algebraMap k R a * e) * (algebraMap k R b * e)
        rw [map_mul]
        symm
        calc
          (algebraMap k R a * e) * (algebraMap k R b * e)
              = algebraMap k R a * (e * algebraMap k R b) * e := by simp [mul_assoc]
          _ = algebraMap k R a * (algebraMap k R b * e) * e := by
            rw [← Algebra.commutes b e]
          _ = algebraMap k R a * algebraMap k R b * (e * e) := by simp [mul_assoc]
          _ = algebraMap k R a * algebraMap k R b * e := by rw [he.eq]
      map_zero' := by
        apply Subtype.ext
        change algebraMap k R 0 * e = 0
        simp
      map_add' := by
        intro a b
        apply Subtype.ext
        change algebraMap k R (a + b) * e =
          algebraMap k R a * e + algebraMap k R b * e
        simp [add_mul] }
  commutes' := by
    intro c x
    apply Subtype.ext
    have hx1 : e * x.1 = x.1 := ((Subsemigroup.mem_corner_iff he).mp x.2).1
    have hx2 : x.1 * e = x.1 := ((Subsemigroup.mem_corner_iff he).mp x.2).2
    change (algebraMap k R c * e) * x.1 = x.1 * (algebraMap k R c * e)
    calc
      (algebraMap k R c * e) * x.1 = algebraMap k R c * x.1 := by rw [mul_assoc, hx1]
      _ = x.1 * algebraMap k R c := Algebra.commutes c x.1
      _ = x.1 * e * algebraMap k R c := by rw [hx2]
      _ = x.1 * (algebraMap k R c * e) := by rw [mul_assoc, Algebra.commutes]
  smul_def' := by
    intro c x
    apply Subtype.ext
    change c • x.1 = (algebraMap k R c * e) * x.1
    have hx : e * x.1 = x.1 := ((Subsemigroup.mem_corner_iff he).mp x.2).1
    rw [mul_assoc, hx, Algebra.smul_def]

/-- Triangulated derived equivalence of two rings via their unbounded derived categories of modules.
For finite-dimensional algebras over a field, this is equivalent to a triangulated equivalence
between the bounded derived categories of finitely generated modules (see [Ric89, Theorem 6.4] and
[Lin18, Theorem 6.3.5]). -/
def DerivedEquivalent (A B : Type) [Ring A] [Ring B] : Prop :=
  letI : HasDerivedCategory.{1} (ModuleCat.{0} A) := HasDerivedCategory.standard _
  letI : HasDerivedCategory.{1} (ModuleCat.{0} B) := HasDerivedCategory.standard _
  ∃ (e : DerivedCategory (ModuleCat.{0} A) ≌ DerivedCategory (ModuleCat.{0} B))
    (_ : e.functor.CommShift ℤ), e.functor.IsTriangulated

/-- Derived equivalence is reflexive. -/
@[category test, AMS 20]
theorem derivedEquivalent_refl (A : Type) [Ring A] : DerivedEquivalent A A := by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} A) := HasDerivedCategory.standard _
  exact ⟨CategoryTheory.Equivalence.refl, inferInstance, inferInstance⟩

/-- A normal subgroup has normalizer equal to the whole group. -/
@[category test, AMS 20]
theorem normalizer_eq_top_of_normal {G : Type} [Group G] (D : Subgroup G) [D.Normal] :
    Subgroup.normalizer (D : Set G) = ⊤ :=
  Subgroup.normalizer_eq_top (H := D)

/-- The Brauer image of zero is zero. -/
@[category test, AMS 20]
theorem brauerImage_zero {k G : Type} [CommRing k] [Group G] [Fintype G] (D : Subgroup G) :
    brauerImage (k := k) D (0 : MonoidAlgebra k G) = 0 := by
  simp [brauerImage]

/-- The identity element of a block corner is the block idempotent. -/
@[category test, AMS 20]
theorem corner_one {k G : Type} [Field k] [Group G] {b : MonoidAlgebra k G}
    (hb : IsIdempotentElem b) :
    (1 : hb.Corner).1 = b :=
  rfl

/-- If a defect group is normal, the Brauer correspondent is taken in $k[G]$ itself. -/
@[category test, AMS 20]
theorem normal_defect_normalizer_eq_top {G : Type} [Group G] [Fintype G]
    {k : Type} [Field k] {p : ℕ} {b : MonoidAlgebra k G} {D : Subgroup G}
    (_hb : IsBlockIdempotent (k := k) b) (_hD : IsDefectGroupOf p b D) [D.Normal] :
    Subgroup.normalizer (D : Set G) = ⊤ :=
  Subgroup.normalizer_eq_top (H := D)

/--
The modular formulation of Broué's abelian defect group conjecture ([AKO11, Conjecture 5.48]).
If $D$ is an abelian defect group of a block idempotent
$b$ of $k[G]$, and $b_D$ is its Brauer correspondent in $k[N_G(D)]$, then the block algebras
$k[G]b$ and $k[N_G(D)]b_D$ are derived equivalent.
-/
@[category research open, AMS 20]
theorem broue_abelian_defect_group_conjecture :
    ∀ (p : ℕ), p.Prime →
      ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
        (G : Type) [Group G] [Fintype G]
        (b : MonoidAlgebra k G) (D : Subgroup G),
        IsBlockIdempotent b → IsDefectGroupOf p b D →
          (∀ x y : D, x * y = y * x) →
            ∀ (bD : MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
              (hb : IsIdempotentElem b) (hbD : IsIdempotentElem bD),
              IsBrauerCorrespondent b D bD →
                DerivedEquivalent hb.Corner hbD.Corner := by
  sorry

end BroueAbelianDefectGroupConjecture
