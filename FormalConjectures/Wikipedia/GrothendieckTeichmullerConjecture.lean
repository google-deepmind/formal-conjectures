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
# Grothendieck–Teichmüller Conjecture

The **profinite Grothendieck–Teichmüller group** $\widehat{GT}$, introduced by Drinfeld (1990)
following Grothendieck's *Esquisse d'un Programme* (1984), is a profinite group parametrizing
certain continuous automorphisms of the profinite completion $\widehat{F}_2$ of the free group
on two generators $x, y$ that extend compatibly across the genus-$0$ Teichmüller tower.

Explicitly, following Drinfeld (1990) and Schneps (1997), let $\widehat{\mathbb{Z}}$ denote the
ring of profinite integers, $\widehat{F}_2$ the profinite completion of $F_2 = \langle x, y
\rangle$, and $\widehat{F}_2'$ the closure of its commutator subgroup. An element of
$\widehat{GT}$ is given by a pair $(\lambda, f) \in \widehat{\mathbb{Z}}^\times \times
\widehat{F}_2'$ inducing a continuous automorphism $F_{\lambda, f}$ of $\widehat{F}_2$ via
$x \mapsto x^\lambda$ and $y \mapsto f^{-1} y^\lambda f$, subject to Drinfeld's three defining
relations:
1. *(2-cycle)* $\theta(f) f = 1$, where $\theta \in \operatorname{Aut}(\widehat{F}_2)$ swaps
   $x \leftrightarrow y$;
2. *(3-cycle / hexagon)* $\omega^2(f x^m) \omega(f x^m) (f x^m) = 1$ with $2m + 1 = \lambda$,
   where $\omega \in \operatorname{Aut}(\widehat{F}_2)$ sends $x \mapsto y$ and
   $y \mapsto (xy)^{-1}$;
3. *(5-cycle / pentagon)* $\rho^4(\tilde{f}) \rho^3(\tilde{f}) \rho^2(\tilde{f})
   \rho(\tilde{f}) \tilde{f} = 1$ inside the profinite completion $\widehat{K}(0, 5)$ of the pure
   genus-$0$ mapping class group $K(0, 5) = \ker(M(0, 5) \to S_5)$, where $\tilde{f}$ is the image
   of $f$ under $x \mapsto \sigma_1^2$, $y \mapsto \sigma_2^2$ and $\rho$ is conjugation by
   $c = (\sigma_4 \sigma_3 \sigma_2 \sigma_1)^3 \in M(0, 5)$.

By Schneps (1997, §1.2, Lemma 2), pairs $(\lambda, f)$ in $\widehat{GT}$ are in bijection with
continuous automorphisms $\Phi$ of the profinite mapping class group $\widehat{M}(0, 5)$ such that
both $\Phi$ and $\Phi^{-1}$ satisfy $\sigma_1 \mapsto \sigma_1^\lambda$ and
$c \mapsto c \tilde{f}$ for some $(\lambda, f) \in \widehat{\mathbb{Z}}^\times \times
\widehat{F}_2'$, with multiplication given by composition of automorphisms (corresponding to
$(\lambda, f)(\mu, g) = (\lambda\mu, f F_{\lambda, f}(g))$). Endowed with the compact-open
topology on continuous automorphisms of $\widehat{M}(0, 5)$ (which coincides with Florian Pop's
profinite inverse-limit topology), $\widehat{GT}$ is a topological (profinite) group.

By work of Belyi, Drinfeld, and Ihara, there is a canonical continuous injective homomorphism
$\operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \hookrightarrow \widehat{GT}$, and the
**Grothendieck–Teichmüller conjecture** asserts that this canonical embedding is an isomorphism of
profinite (topological) groups. The Lean statement `grothendieck_teichmuller_conjecture` below
formalizes the weaker abstract topological group isomorphism
`Nonempty (Field.absoluteGaloisGroup ℚ ≃ₜ* GrothendieckTeichmullerGroup)` rather than surjectivity
of the canonical Belyi–Drinfeld–Ihara embedding.

*References:*
- [Wikipedia: Grothendieck–Teichmüller
  group](https://en.wikipedia.org/wiki/Grothendieck%E2%80%93Teichm%C3%BCller_group)
- [MathOverflow
  64146](https://mathoverflow.net/questions/64146/grothendieck-teichm%c3%bcller-conjecture)
- V. G. Drinfeld, *On quasitriangular quasi-Hopf algebras and on a group that is closely connected
  with $\operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$*, Algebra i Analiz **2** (1990),
  no. 4, 149–181; translation in *Leningrad Math. J.* **2** (1991), no. 4, 829–860.
- L. Schneps, [*The Grothendieck–Teichmüller group $\widehat{GT}$: a
  survey*](https://webusers.imj-prg.fr/~leila.schneps/SchnepsGT.pdf), in *Geometric Galois
  Actions, 1*, LMS Lecture Note Ser. **242**, Cambridge Univ. Press, 1997, pp. 183–203.
-/

@[expose] public section

open CategoryTheory ProfiniteGrp

namespace GrothendieckTeichmullerConjecture

/-! ### Section 1: The free profinite group $\widehat{F}_2$ and its automorphisms -/

/-- The free profinite group $\widehat{F}_2$ on two generators, defined as the profinite
completion of `FreeGroup (Fin 2)`. -/
noncomputable abbrev FreeProfiniteGroup2 : ProfiniteGrp :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (FreeGroup (Fin 2)))

/-- First canonical generator $x$ of $\widehat{F}_2$. -/
noncomputable def genX : FreeProfiniteGroup2 :=
  ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (FreeGroup (Fin 2))) (FreeGroup.of 0)

/-- Second canonical generator $y$ of $\widehat{F}_2$. -/
noncomputable def genY : FreeProfiniteGroup2 :=
  ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (FreeGroup (Fin 2))) (FreeGroup.of 1)

/-- Third generator $z = (xy)^{-1}$ of $\widehat{F}_2$, satisfying $xyz = 1$. -/
noncomputable def genZ : FreeProfiniteGroup2 := (genX * genY)⁻¹

/-- The closed commutator (derived) subgroup $\widehat{F}_2'$ of $\widehat{F}_2$. -/
noncomputable def derivedSubgroup : Subgroup FreeProfiniteGroup2 :=
  (commutator FreeProfiniteGroup2).topologicalClosure

/-- Lift a pair of elements `(a, b)` of a profinite group `P` to the unique continuous
homomorphism $\widehat{F}_2 \to P$ sending $x \mapsto a$ and $y \mapsto b$. -/
noncomputable def liftF2 {P : ProfiniteGrp} (a b : P) : FreeProfiniteGroup2 ⟶ P :=
  ProfiniteGrp.ProfiniteCompletion.lift <| GrpCat.ofHom <| FreeGroup.lift ![a, b]

/-- Evaluation of `liftF2 a b` on `genX`. -/
@[category API, AMS 20]
theorem liftF2_genX {P : ProfiniteGrp} (a b : P) : liftF2 a b genX = a := by
  have h := ConcreteCategory.congr_hom
    (ProfiniteGrp.ProfiniteCompletion.lift_eta (P := P) (GrpCat.ofHom (FreeGroup.lift ![a, b])))
    (FreeGroup.of 0)
  change liftF2 a b genX = (FreeGroup.lift ![a, b]) (FreeGroup.of 0) at h
  rw [h, FreeGroup.lift_apply_of]
  rfl

/-- Evaluation of `liftF2 a b` on `genY`. -/
@[category API, AMS 20]
theorem liftF2_genY {P : ProfiniteGrp} (a b : P) : liftF2 a b genY = b := by
  have h := ConcreteCategory.congr_hom
    (ProfiniteGrp.ProfiniteCompletion.lift_eta (P := P) (GrpCat.ofHom (FreeGroup.lift ![a, b])))
    (FreeGroup.of 1)
  change liftF2 a b genY = (FreeGroup.lift ![a, b]) (FreeGroup.of 1) at h
  rw [h, FreeGroup.lift_apply_of]
  rfl

/-- Uniqueness of continuous homomorphisms out of $\widehat{F}_2$ determined by images of
`genX` and `genY`. -/
@[category API, AMS 20]
theorem hom_ext_F2 {P : ProfiniteGrp} {φ ψ : FreeProfiniteGroup2 ⟶ P}
    (hx : φ genX = ψ genX) (hy : φ genY = ψ genY) : φ = ψ := by
  apply ProfiniteGrp.ProfiniteCompletion.lift_unique
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- The order-$2$ automorphism $\theta$ of $\widehat{F}_2$ swapping $x \leftrightarrow y$. -/
noncomputable def theta : FreeProfiniteGroup2 ⟶ FreeProfiniteGroup2 :=
  liftF2 genY genX

/-- The order-$3$ automorphism $\omega$ of $\widehat{F}_2$ sending $x \mapsto y$ and
$y \mapsto (xy)^{-1}$. -/
noncomputable def omega : FreeProfiniteGroup2 ⟶ FreeProfiniteGroup2 :=
  liftF2 genY genZ

/-- $\theta^2 = \mathrm{id}$ on $\widehat{F}_2$. -/
@[category API, AMS 20]
theorem theta_comp_theta : CategoryStruct.comp theta theta = 𝟙 FreeProfiniteGroup2 := by
  apply hom_ext_F2
  · change theta (theta genX) = genX
    rw [theta, liftF2_genX, liftF2_genY]
  · change theta (theta genY) = genY
    rw [theta, liftF2_genY, liftF2_genX]

/-- $\omega^3 = \mathrm{id}$ on $\widehat{F}_2$. -/
@[category API, AMS 20]
theorem omega_cubed :
    CategoryStruct.comp omega (CategoryStruct.comp omega omega) = 𝟙 FreeProfiniteGroup2 := by
  have hz : omega genZ = genX := by
    rw [genZ, map_inv, map_mul, omega, liftF2_genX, liftF2_genY, genZ]
    group
  apply hom_ext_F2
  · change omega (omega (omega genX)) = genX
    rw [omega, liftF2_genX, liftF2_genY, ← omega, hz]
  · change omega (omega (omega genY)) = genY
    rw [omega, liftF2_genY, ← omega, hz, omega, liftF2_genX]

/-- The continuous endomorphism $F_{\lambda, f}$ of $\widehat{F}_2$ associated to a pair
$(\lambda, f) \in \widehat{\mathbb{Z}}^\times \times \widehat{F}_2$, sending
$x \mapsto x^\lambda$ and $y \mapsto f^{-1} y^\lambda f$. -/
noncomputable def endoOfPair (lam : ProfiniteIntˣ) (f : FreeProfiniteGroup2) :
    FreeProfiniteGroup2 ⟶ FreeProfiniteGroup2 :=
  liftF2 (zhatPow genX lam.val) (f⁻¹ * zhatPow genY lam.val * f)

/-- Composition law of Drinfeld's endomorphisms:
$F_{\lambda_1, f_1} \circ F_{\lambda_2, f_2} = F_{\lambda_1 \lambda_2,\,
f_1 F_{\lambda_1, f_1}(f_2)}$. -/
@[category API, AMS 20]
theorem endoOfPair_comp (lam₁ lam₂ : ProfiniteIntˣ) (f₁ f₂ : FreeProfiniteGroup2) :
    CategoryStruct.comp (endoOfPair lam₂ f₂) (endoOfPair lam₁ f₁) =
      endoOfPair (lam₁ * lam₂) (f₁ * endoOfPair lam₁ f₁ f₂) := by
  have hx : ∀ (l : ProfiniteIntˣ) (g : FreeProfiniteGroup2),
      endoOfPair l g genX = zhatPow genX l.val := fun _ _ => liftF2_genX _ _
  have hy : ∀ (l : ProfiniteIntˣ) (g : FreeProfiniteGroup2),
      endoOfPair l g genY = g⁻¹ * zhatPow genY l.val * g := fun _ _ => liftF2_genY _ _
  apply hom_ext_F2
  · change endoOfPair lam₁ f₁ (endoOfPair lam₂ f₂ genX) = _
    rw [hx, map_zhatPow, hx, hx, ← zhatPow_mul]; rfl
  · change endoOfPair lam₁ f₁ (endoOfPair lam₂ f₂ genY) = _
    rw [hy]; simp only [map_mul, map_inv, map_zhatPow]
    rw [hy, hy, zhatPow_conj, ← zhatPow_mul]
    change (endoOfPair lam₁ f₁ f₂)⁻¹ * (f₁⁻¹ * zhatPow genY (lam₁ * lam₂).val * f₁) *
      endoOfPair lam₁ f₁ f₂ = _
    group

/-! ### Section 2: The genus-$0$ mapping class group $M(0, 5)$ and pure subgroup $K(0, 5)$ -/

/-- The defining relators of the genus-$0$ $5$-point mapping class group $M(0, 5)$ on the four
Artin braid generators $\sigma_1, \sigma_2, \sigma_3, \sigma_4$ (indexed by `Fin 4`):
braid relations, far commutations, the sphere relation
$\sigma_4 \sigma_3 \sigma_2 \sigma_1^2 \sigma_2 \sigma_3 \sigma_4 = 1$, and the center relation
$(\sigma_1 \sigma_2 \sigma_3 \sigma_4)^5 = 1$. -/
def mappingClass05Relators : Set (FreeGroup (Fin 4)) :=
  let s (i : Fin 4) : FreeGroup (Fin 4) := FreeGroup.of i
  { s 0 * s 1 * s 0 * (s 1 * s 0 * s 1)⁻¹,
    s 1 * s 2 * s 1 * (s 2 * s 1 * s 2)⁻¹,
    s 2 * s 3 * s 2 * (s 3 * s 2 * s 3)⁻¹,
    s 0 * s 2 * (s 2 * s 0)⁻¹,
    s 0 * s 3 * (s 3 * s 0)⁻¹,
    s 1 * s 3 * (s 3 * s 1)⁻¹,
    s 3 * s 2 * s 1 * s 0 * s 0 * s 1 * s 2 * s 3,
    (s 0 * s 1 * s 2 * s 3) ^ 5 }

/-- The genus-$0$ $5$-point mapping class group $M(0, 5)$. -/
abbrev MappingClassGroup05 : Type := PresentedGroup mappingClass05Relators

/-- The canonical generators $\sigma_1, \sigma_2, \sigma_3, \sigma_4$ of $M(0, 5)$. -/
def m05Gen (i : Fin 4) : MappingClassGroup05 := PresentedGroup.of i

/-- The natural surjection $M(0, 5) \to S_5$ sending $\sigma_i$ to the adjacent transposition
$(i, i + 1)$. -/
def toPerm5 : MappingClassGroup05 →* Equiv.Perm (Fin 5) :=
  PresentedGroup.toGroup
    (f := fun i : Fin 4 => Equiv.swap i.castSucc i.succ)
    (by
      intro r hr
      simp only [mappingClass05Relators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [FreeGroup.lift_apply_of] <;> decide)

/-- The pure genus-$0$ $5$-point mapping class group $K(0, 5) = \ker(M(0, 5) \to S_5)$, which
is isomorphic to $\pi_1(\mathcal{M}_{0, 5})$. -/
def PureMappingClassGroup05 : Subgroup MappingClassGroup05 := toPerm5.ker

/-- The cyclic element $a = \sigma_4 \sigma_3 \sigma_2 \sigma_1 \in M(0, 5)$. -/
def m05ElemA : MappingClassGroup05 := m05Gen 3 * m05Gen 2 * m05Gen 1 * m05Gen 0

/-- The order-$5$ cyclic element $c = (\sigma_4 \sigma_3 \sigma_2 \sigma_1)^3 \in M(0, 5)$. -/
def m05ElemC : MappingClassGroup05 := m05ElemA ^ 3

/-- Helper extracting equality in `MappingClassGroup05` from a relator in
`mappingClass05Relators`. -/
@[category API, AMS 20]
theorem m05_rel_eq_one {r : FreeGroup (Fin 4)} (hr : r ∈ mappingClass05Relators) :
    PresentedGroup.mk mappingClass05Relators r = (1 : MappingClassGroup05) :=
  (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)

/-- In $M(0, 5)$, $a = \sigma_4 \sigma_3 \sigma_2 \sigma_1$ is the inverse of
$\sigma_1 \sigma_2 \sigma_3 \sigma_4$. -/
@[category API, AMS 20]
theorem m05ElemA_eq_inv : m05ElemA = (m05Gen 0 * m05Gen 1 * m05Gen 2 * m05Gen 3)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have h := m05_rel_eq_one (by simp [mappingClass05Relators] :
    FreeGroup.of (3 : Fin 4) * FreeGroup.of 2 * FreeGroup.of 1 * FreeGroup.of 0 *
      FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 3 ∈
      mappingClass05Relators)
  simpa [m05ElemA, m05Gen, PresentedGroup.of, mul_assoc] using h

/-- The pure braid element $x_{12} = \sigma_1^2 \in K(0, 5)$. -/
def k05GenX12 : PureMappingClassGroup05 :=
  ⟨m05Gen 0 ^ 2, by
    change toPerm5 (m05Gen 0 ^ 2) = 1
    rw [map_pow, toPerm5, m05Gen, PresentedGroup.toGroup.of]
    decide⟩

/-- The pure braid element $x_{23} = \sigma_2^2 \in K(0, 5)$. -/
def k05GenX23 : PureMappingClassGroup05 :=
  ⟨m05Gen 1 ^ 2, by
    change toPerm5 (m05Gen 1 ^ 2) = 1
    rw [map_pow, toPerm5, m05Gen, PresentedGroup.toGroup.of]
    decide⟩

/-- Conjugation by $c = (\sigma_4 \sigma_3 \sigma_2 \sigma_1)^3$ restricts to a group
automorphism $\rho$ of $K(0, 5)$. -/
def rhoDiscrete : PureMappingClassGroup05 →* PureMappingClassGroup05 where
  toFun g := ⟨m05ElemC⁻¹ * g.val * m05ElemC, by
    have hnorm : PureMappingClassGroup05.Normal := MonoidHom.normal_ker toPerm5
    have h := hnorm.conj_mem' g.val g.property m05ElemC
    simpa [mul_assoc] using h⟩
  map_one' := by ext; simp
  map_mul' x y := by
    ext
    change m05ElemC⁻¹ * (x.val * y.val) * m05ElemC =
      (m05ElemC⁻¹ * x.val * m05ElemC) * (m05ElemC⁻¹ * y.val * m05ElemC)
    group

/-- Profinite completion $\widehat{M}(0, 5)$ of $M(0, 5)$. -/
noncomputable abbrev M05Hat : ProfiniteGrp :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of MappingClassGroup05)

/-- Profinite completion $\widehat{K}(0, 5)$ of $K(0, 5)$. -/
noncomputable abbrev K05Hat : ProfiniteGrp :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of PureMappingClassGroup05)

/-- Image of $\sigma_1$ in $\widehat{M}(0, 5)$. -/
noncomputable def sigma1Hat : M05Hat :=
  ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of MappingClassGroup05) (m05Gen 0)

/-- Image of $\sigma_2$ in $\widehat{M}(0, 5)$. -/
noncomputable def sigma2Hat : M05Hat :=
  ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of MappingClassGroup05) (m05Gen 1)

/-- Image of $c = (\sigma_4 \sigma_3 \sigma_2 \sigma_1)^3$ in $\widehat{M}(0, 5)$. -/
noncomputable def cHat : M05Hat :=
  ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of MappingClassGroup05) m05ElemC

/-- Canonical morphism $\widehat{K}(0, 5) \to \widehat{M}(0, 5)$ induced by inclusion
$K(0, 5) \hookrightarrow M(0, 5)$. -/
noncomputable def inclK05ToM05 : K05Hat ⟶ M05Hat :=
  ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom PureMappingClassGroup05.subtype)

/-- Canonical morphism $\widehat{F}_2 \to \widehat{K}(0, 5)$ sending $x \mapsto x_{12} = \sigma_1^2$
and $y \mapsto x_{23} = \sigma_2^2$. -/
noncomputable def embedF2ToK05 : FreeProfiniteGroup2 ⟶ K05Hat :=
  liftF2
    (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of PureMappingClassGroup05) k05GenX12)
    (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of PureMappingClassGroup05) k05GenX23)

/-- Canonical morphism $\widehat{F}_2 \to \widehat{M}(0, 5)$ sending $x \mapsto \sigma_1^2$ and
$y \mapsto \sigma_2^2$. -/
noncomputable def embedF2ToM05 : FreeProfiniteGroup2 ⟶ M05Hat :=
  CategoryStruct.comp embedF2ToK05 inclK05ToM05

/-- The order-$5$ continuous automorphism $\widehat{\rho}$ of $\widehat{K}(0, 5)$ induced by
conjugation by $c$. -/
noncomputable def rhoHat : K05Hat ⟶ K05Hat :=
  ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom rhoDiscrete)

/-! ### Section 3: Drinfeld's defining relations and the group $\widehat{GT}$ -/

/-- Drinfeld's 2-cycle relation (I): $\theta(f) f = 1$ in $\widehat{F}_2$. -/
def SatisfiesRelI (f : FreeProfiniteGroup2) : Prop :=
  theta f * f = 1

/-- Drinfeld's 3-cycle (hexagon) relation (II):
$\omega^2(f x^m) \omega(f x^m) (f x^m) = 1$ in $\widehat{F}_2$, where $m = (\lambda - 1)/2$. -/
def SatisfiesRelII (lam : ProfiniteIntˣ) (f : FreeProfiniteGroup2) : Prop :=
  let m := halfPred lam
  let u := f * zhatPow genX m
  omega (omega u) * omega u * u = 1

/-- Drinfeld's 5-cycle (pentagon) relation (III):
$\widehat{\rho}^4(\tilde{f}) \widehat{\rho}^3(\tilde{f}) \widehat{\rho}^2(\tilde{f})
\widehat{\rho}(\tilde{f}) \tilde{f} = 1$ in $\widehat{K}(0, 5)$. -/
def SatisfiesRelIII (f : FreeProfiniteGroup2) : Prop :=
  let ft := embedF2ToK05 f
  rhoHat (rhoHat (rhoHat (rhoHat ft))) *
    rhoHat (rhoHat (rhoHat ft)) *
    rhoHat (rhoHat ft) *
    rhoHat ft * ft = 1

/-- The identity pair $(1, 1)$ satisfies Drinfeld's three defining relations. -/
@[category test, AMS 20]
theorem one_satisfies_drinfeld_relations :
    SatisfiesRelI 1 ∧ SatisfiesRelII 1 1 ∧ SatisfiesRelIII 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [SatisfiesRelI]
  · simp [SatisfiesRelII, halfPred_one, zhatPow_zero]
  · simp [SatisfiesRelIII]

/-- The complex conjugation pair $(-1, 1)$ satisfies Drinfeld's three defining relations. -/
@[category test, AMS 20]
theorem neg_one_satisfies_drinfeld_relations :
    SatisfiesRelI 1 ∧ SatisfiesRelII (-1) 1 ∧ SatisfiesRelIII 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [SatisfiesRelI]
  · simp only [SatisfiesRelII, halfPred_neg_one, zhatPow_neg_one, one_mul]
    have h1 : omega genX⁻¹ = genY⁻¹ := by simp [omega, liftF2_genX]
    have h2 : omega (omega genX⁻¹) = genZ⁻¹ := by rw [h1]; simp [omega, liftF2_genY]
    rw [h2, h1, genZ, inv_inv]
    group
  · simp [SatisfiesRelIII]

/-- The group of continuous automorphisms of $\widehat{M}(0, 5)$, with composition as
multiplication and the compact-open (Arens) topological group structure induced by
$\Phi \mapsto (\Phi, \Phi^{-1}) \in \operatorname{Hom}_{\mathrm{cont}}(\widehat{M}(0, 5),
\widehat{M}(0, 5))^2$. -/
structure M05HatAut where
  toContinuousMulEquiv : M05Hat ≃ₜ* M05Hat

namespace M05HatAut

/-- Extensionality for continuous automorphisms of $\widehat{M}(0, 5)$. -/
@[category API, AMS 20]
theorem ext {Φ Ψ : M05HatAut}
    (h : ∀ x : M05Hat, Φ.toContinuousMulEquiv x = Ψ.toContinuousMulEquiv x) : Φ = Ψ := by
  cases Φ; cases Ψ
  congr 1
  exact ContinuousMulEquiv.ext h

noncomputable instance : Group M05HatAut where
  one := ⟨ContinuousMulEquiv.refl M05Hat⟩
  mul Φ Ψ := ⟨Ψ.toContinuousMulEquiv.trans Φ.toContinuousMulEquiv⟩
  inv Φ := ⟨Φ.toContinuousMulEquiv.symm⟩
  mul_assoc Φ Ψ Χ := ext fun _ => rfl
  one_mul Φ := ext fun _ => rfl
  mul_one Φ := ext fun _ => rfl
  inv_mul_cancel Φ := ext fun x => ContinuousMulEquiv.symm_apply_apply _ x

/-- Underlying `ContinuousMonoidHom` of a continuous automorphism of $\widehat{M}(0, 5)$. -/
noncomputable def toCMH (Φ : M05HatAut) : M05Hat →ₜ* M05Hat :=
  { Φ.toContinuousMulEquiv.toMonoidHom with
    continuous_toFun := Φ.toContinuousMulEquiv.continuous_toFun }

/-- The embedding $\Phi \mapsto (\Phi, \Phi^{-1})$ into pairs of continuous endomorphisms of
$\widehat{M}(0, 5)$. -/
noncomputable def embedPair (Φ : M05HatAut) :
    (M05Hat →ₜ* M05Hat) × (M05Hat →ₜ* M05Hat) :=
  (Φ.toCMH, Φ⁻¹.toCMH)

noncomputable instance : TopologicalSpace M05HatAut :=
  TopologicalSpace.induced embedPair inferInstance

/-- `embedPair` is continuous by definition of the induced topology on `M05HatAut`. -/
@[category API, AMS 20]
theorem continuous_embedPair : Continuous embedPair := continuous_induced_dom

instance : IsTopologicalGroup M05HatAut where
  continuous_mul := by
    rw [continuous_induced_rng]
    refine Continuous.prodMk ?_ ?_
    · change Continuous fun p : M05HatAut × M05HatAut => p.1.toCMH.comp p.2.toCMH
      have h1 : Continuous fun p : M05HatAut × M05HatAut => (p.2.toCMH, p.1.toCMH) :=
        (continuous_fst.comp (continuous_embedPair.comp continuous_snd)).prodMk
          (continuous_fst.comp (continuous_embedPair.comp continuous_fst))
      exact ContinuousMonoidHom.continuous_comp.comp h1
    · change Continuous fun p : M05HatAut × M05HatAut => p.2⁻¹.toCMH.comp p.1⁻¹.toCMH
      have h2 : Continuous fun p : M05HatAut × M05HatAut => (p.1⁻¹.toCMH, p.2⁻¹.toCMH) :=
        (continuous_snd.comp (continuous_embedPair.comp continuous_fst)).prodMk
          (continuous_snd.comp (continuous_embedPair.comp continuous_snd))
      exact ContinuousMonoidHom.continuous_comp.comp h2
  continuous_inv := by
    rw [continuous_induced_rng]
    change Continuous fun Φ : M05HatAut => (Φ⁻¹.toCMH, Φ.toCMH)
    exact (continuous_snd.comp continuous_embedPair).prodMk
      (continuous_fst.comp continuous_embedPair)

/-- View an element of `M05HatAut` as a morphism in `ProfiniteGrp`. -/
noncomputable def toProfiniteHom (Φ : M05HatAut) : M05Hat ⟶ M05Hat :=
  ProfiniteGrp.ofHom Φ.toCMH

/-- The Grothendieck–Teichmüller action condition of Schneps (1997, Lemma 2): $\Phi$ acts on
$\sigma_1$ by $\sigma_1 \mapsto \sigma_1^\lambda$ and on $c$ by $c \mapsto c \tilde{f}$ for some
$(\lambda, f) \in \widehat{\mathbb{Z}}^\times \times \widehat{F}_2'$. -/
def HasGTForm (Φ : M05HatAut) : Prop :=
  ∃ (lam : ProfiniteIntˣ) (f : FreeProfiniteGroup2),
    f ∈ derivedSubgroup ∧
    Φ.toContinuousMulEquiv sigma1Hat = zhatPow sigma1Hat lam.val ∧
    Φ.toContinuousMulEquiv cHat = cHat * embedF2ToM05 f

/-- `HasGTForm` is closed under composition. -/
@[category API, AMS 20]
theorem hasGTForm_mul {Φ Ψ : M05HatAut} (hΦ : HasGTForm Φ) (hΨ : HasGTForm Ψ) :
    HasGTForm (Φ * Ψ) := by
  sorry

/-- The Grothendieck–Teichmüller subgroup of $\operatorname{Aut}_{\mathrm{cont}}(\widehat{M}(0, 5))$
consisting of automorphisms $\Phi$ such that both $\Phi$ and $\Phi^{-1}$ satisfy Schneps's
characterization (1997, Lemma 2). -/
noncomputable def gtSubgroup : Subgroup M05HatAut where
  carrier := {Φ | HasGTForm Φ ∧ HasGTForm Φ⁻¹}
  one_mem' := by
    have h1 : HasGTForm (1 : M05HatAut) :=
      ⟨1, 1, derivedSubgroup.one_mem,
        by change sigma1Hat = zhatPow sigma1Hat 1; rw [zhatPow_one],
        by change cHat = cHat * embedF2ToM05 1; simp⟩
    exact ⟨h1, by simpa using h1⟩
  mul_mem' hΦ hΨ :=
    ⟨hasGTForm_mul hΦ.1 hΨ.1, by rw [mul_inv_rev]; exact hasGTForm_mul hΨ.2 hΦ.2⟩
  inv_mem' hΦ := ⟨hΦ.2, by simpa using hΦ.1⟩

end M05HatAut

/-- Drinfeld's **profinite Grothendieck–Teichmüller group** $\widehat{GT}$, realized as a
topological subgroup of $\operatorname{Aut}_{\mathrm{cont}}(\widehat{M}(0, 5))$ via Schneps
(1997, Lemma 2). -/
abbrev GrothendieckTeichmullerGroup : Type := M05HatAut.gtSubgroup

/-- Every element of $\widehat{GT}$ satisfies Drinfeld's pentagon relation (III) inside
$\widehat{M}(0, 5)$. -/
@[category API, AMS 20]
theorem pentagon_in_M05Hat_of_mem_gt (Φ : GrothendieckTeichmullerGroup)
    {f : FreeProfiniteGroup2}
    (hc : Φ.val.toContinuousMulEquiv cHat = cHat * embedF2ToM05 f) :
    inclK05ToM05
      (rhoHat (rhoHat (rhoHat (rhoHat (embedF2ToK05 f)))) *
        rhoHat (rhoHat (rhoHat (embedF2ToK05 f))) *
        rhoHat (rhoHat (embedF2ToK05 f)) *
        rhoHat (embedF2ToK05 f) * embedF2ToK05 f) = 1 := by
  sorry

/-- Sending each Artin generator $\sigma_i \mapsto \sigma_i^{-1}$ preserves the defining relators
of $M(0, 5)$. -/
@[category API, AMS 20]
theorem m05InvAut_rel {r : FreeGroup (Fin 4)} (hr : r ∈ mappingClass05Relators) :
    FreeGroup.lift (fun i : Fin 4 => (m05Gen i)⁻¹) r = 1 := by
  have hrel := m05_rel_eq_one hr
  simp only [mappingClass05Relators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of] at hrel ⊢
    rw [mul_inv_eq_one]
    simpa [m05Gen, PresentedGroup.of, mul_assoc] using congrArg Inv.inv (eq_of_mul_inv_eq_one hrel)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of] at hrel ⊢
    rw [mul_inv_eq_one]
    simpa [m05Gen, PresentedGroup.of, mul_assoc] using congrArg Inv.inv (eq_of_mul_inv_eq_one hrel)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of] at hrel ⊢
    rw [mul_inv_eq_one]
    simpa [m05Gen, PresentedGroup.of, mul_assoc] using congrArg Inv.inv (eq_of_mul_inv_eq_one hrel)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of] at hrel ⊢
    rw [mul_inv_eq_one]
    simpa [m05Gen, PresentedGroup.of, mul_assoc] using
      (congrArg Inv.inv (eq_of_mul_inv_eq_one hrel)).symm
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of] at hrel ⊢
    rw [mul_inv_eq_one]
    simpa [m05Gen, PresentedGroup.of, mul_assoc] using
      (congrArg Inv.inv (eq_of_mul_inv_eq_one hrel)).symm
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of] at hrel ⊢
    rw [mul_inv_eq_one]
    simpa [m05Gen, PresentedGroup.of, mul_assoc] using
      (congrArg Inv.inv (eq_of_mul_inv_eq_one hrel)).symm
  · simp only [map_mul, FreeGroup.lift_apply_of] at hrel ⊢
    simpa [m05Gen, PresentedGroup.of, mul_assoc] using congrArg Inv.inv hrel
  · simp only [map_pow, map_mul, FreeGroup.lift_apply_of] at hrel ⊢
    have h : (m05Gen 0)⁻¹ * (m05Gen 1)⁻¹ * (m05Gen 2)⁻¹ * (m05Gen 3)⁻¹ = m05ElemA⁻¹ := by
      simp [m05ElemA, mul_assoc]
    rw [h, m05ElemA_eq_inv, inv_inv]
    simpa [m05Gen, PresentedGroup.of] using hrel

/-- The inversion automorphism of $M(0, 5)$ sending every Artin generator
$\sigma_i \mapsto \sigma_i^{-1}$, which induces complex conjugation $(-1, 1) \in \widehat{GT}$. -/
def m05InvAut : MappingClassGroup05 →* MappingClassGroup05 :=
  PresentedGroup.toGroup (f := fun i : Fin 4 => (m05Gen i)⁻¹) (fun _ hr => m05InvAut_rel hr)

/-- `m05InvAut` is an involution on $M(0, 5)$. -/
@[category API, AMS 20]
theorem m05InvAut_comp_self : m05InvAut.comp m05InvAut = MonoidHom.id MappingClassGroup05 := by
  ext i
  change m05InvAut (m05InvAut (m05Gen i)) = m05Gen i
  simp [m05InvAut, m05Gen, PresentedGroup.toGroup.of]

/-- `m05InvAut` fixes the cyclic element $a = \sigma_4 \sigma_3 \sigma_2 \sigma_1$ in $M(0, 5)$. -/
@[category API, AMS 20]
theorem m05InvAut_m05ElemA : m05InvAut m05ElemA = m05ElemA := by
  nth_rw 1 [m05ElemA]
  simp only [map_mul, m05InvAut, m05Gen, PresentedGroup.toGroup.of]
  rw [m05ElemA_eq_inv]
  simp [m05Gen, mul_assoc]

/-- The continuous involution of $\widehat{M}(0, 5)$ induced by `m05InvAut`. -/
noncomputable def m05InvAutHat : M05Hat ⟶ M05Hat :=
  ProfiniteGrp.profiniteCompletion.map (GrpCat.ofHom m05InvAut)

/-- `m05InvAutHat` is an involution on $\widehat{M}(0, 5)$. -/
@[category API, AMS 20]
theorem m05InvAutHat_comp_self :
    CategoryStruct.comp m05InvAutHat m05InvAutHat = 𝟙 M05Hat := by
  have hcomp : CategoryStruct.comp (GrpCat.ofHom m05InvAut) (GrpCat.ofHom m05InvAut) =
      𝟙 (GrpCat.of MappingClassGroup05) := by
    ext i
    exact DFunLike.congr_fun m05InvAut_comp_self (m05Gen i)
  have hmap := congrArg ProfiniteGrp.profiniteCompletion.map hcomp
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hmap
  exact hmap

/-- Evaluation of `m05InvAutHat` on elements coming from $M(0, 5)$. -/
@[category API, AMS 20]
theorem m05InvAutHat_etaFn (g : MappingClassGroup05) :
    m05InvAutHat (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of MappingClassGroup05) g) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of MappingClassGroup05) (m05InvAut g) :=
  ConcreteCategory.congr_hom
    (ProfiniteGrp.ProfiniteCompletion.lift_eta (P := M05Hat)
      (CategoryStruct.comp (GrpCat.ofHom m05InvAut)
        (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of MappingClassGroup05)))) g

/-- The continuous automorphism of $\widehat{M}(0, 5)$ given by `m05InvAutHat`. -/
noncomputable def complexConjAut : M05HatAut :=
  ⟨{ toFun := m05InvAutHat
     invFun := m05InvAutHat
     left_inv := fun x => congrArg (fun f : M05Hat ⟶ M05Hat => f x) m05InvAutHat_comp_self
     right_inv := fun x => congrArg (fun f : M05Hat ⟶ M05Hat => f x) m05InvAutHat_comp_self
     map_mul' := m05InvAutHat.hom.map_mul'
     continuous_toFun := m05InvAutHat.hom.continuous_toFun
     continuous_invFun := m05InvAutHat.hom.continuous_toFun }⟩

/-- The complex conjugation element $(-1, 1)$ inside `GrothendieckTeichmullerGroup`. -/
noncomputable def complexConj : GrothendieckTeichmullerGroup :=
  have hΦ1 : complexConjAut.toContinuousMulEquiv sigma1Hat =
      zhatPow sigma1Hat (-1 : ProfiniteIntˣ).val := by
    change m05InvAutHat sigma1Hat = zhatPow sigma1Hat (-1)
    rw [zhatPow_neg_one, sigma1Hat, m05InvAutHat_etaFn]
    have h0 : m05InvAut (m05Gen 0) = (m05Gen 0)⁻¹ := by
      simp [m05InvAut, m05Gen, PresentedGroup.toGroup.of]
    rw [h0]
    exact (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of MappingClassGroup05)).hom.map_inv
      (m05Gen 0)
  have hΦc : complexConjAut.toContinuousMulEquiv cHat = cHat * embedF2ToM05 1 := by
    change m05InvAutHat cHat = cHat * embedF2ToM05 1
    rw [map_one, mul_one, cHat, m05InvAutHat_etaFn]
    have hc : m05InvAut m05ElemC = m05ElemC := by
      rw [m05ElemC, map_pow, m05InvAut_m05ElemA]
    rw [hc]
  have hform : M05HatAut.HasGTForm complexConjAut :=
    ⟨-1, 1, derivedSubgroup.one_mem, hΦ1, hΦc⟩
  ⟨complexConjAut, hform, by
    have hinv : complexConjAut⁻¹ = complexConjAut := M05HatAut.ext fun _ => rfl
    rw [hinv]
    exact hform⟩

/-- Complex conjugation has order dividing $2$ in $\widehat{GT}$. -/
@[category test, AMS 20]
theorem complexConj_sq : complexConj * complexConj = 1 := by
  apply Subtype.ext
  apply M05HatAut.ext
  intro x
  exact congrArg (fun f : M05Hat ⟶ M05Hat => f x) m05InvAutHat_comp_self

/-- Complex conjugation is nontrivial in $\widehat{GT}$, verified via the abelianization
$M(0, 5) \to \mathbb{Z}/4\mathbb{Z}$. -/
@[category test, AMS 20]
theorem complexConj_ne_one : complexConj ≠ 1 := by
  let ab : MappingClassGroup05 →* Multiplicative (ZMod 4) :=
    PresentedGroup.toGroup (f := fun _ : Fin 4 => Multiplicative.ofAdd (1 : ZMod 4)) (by
      intro r hr
      simp only [mappingClass05Relators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [FreeGroup.lift_apply_of] <;> decide)
  let abHat : M05Hat ⟶ ProfiniteGrp.of (Multiplicative (ZMod 4)) :=
    ProfiniteGrp.ProfiniteCompletion.lift (GrpCat.ofHom ab)
  intro hEq
  have hact : complexConjAut.toContinuousMulEquiv sigma1Hat = sigma1Hat := by
    have hval := congrArg Subtype.val hEq
    exact congrArg (fun Φ : M05HatAut => Φ.toContinuousMulEquiv sigma1Hat) hval
  have hinv : complexConjAut.toContinuousMulEquiv sigma1Hat = sigma1Hat⁻¹ := by
    change m05InvAutHat sigma1Hat = sigma1Hat⁻¹
    rw [sigma1Hat, m05InvAutHat_etaFn]
    have h0 : m05InvAut (m05Gen 0) = (m05Gen 0)⁻¹ := by
      simp [m05InvAut, m05Gen, PresentedGroup.toGroup.of]
    rw [h0]
    exact (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of MappingClassGroup05)).hom.map_inv
      (m05Gen 0)
  have hsig : sigma1Hat = sigma1Hat⁻¹ := hact.symm.trans hinv
  have hmap := congrArg abHat hsig
  rw [map_inv] at hmap
  have heval : abHat sigma1Hat = Multiplicative.ofAdd (1 : ZMod 4) := by
    have h := ConcreteCategory.congr_hom
      (ProfiniteGrp.ProfiniteCompletion.lift_eta
        (P := ProfiniteGrp.of (Multiplicative (ZMod 4))) (GrpCat.ofHom ab)) (m05Gen 0)
    change abHat sigma1Hat = ab (m05Gen 0) at h
    rw [h]
    simp [ab, m05Gen, PresentedGroup.toGroup.of]
  rw [heval] at hmap
  apply_fun Multiplicative.toAdd at hmap
  have h1 : (1 : ZMod 4) = -1 := by simpa using hmap
  exact absurd h1 (by decide)

/-! ### Section 4: The Grothendieck–Teichmüller Conjecture -/

/-- **Grothendieck–Teichmüller Conjecture (abstract topological group isomorphism form)**: The
absolute Galois group $\operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ (with the Krull
topology) is isomorphic as a topological (profinite) group to Drinfeld's profinite
Grothendieck–Teichmüller group $\widehat{GT}$.

Note: The full Grothendieck–Teichmüller conjecture asserts more specifically that the canonical
Belyi–Drinfeld–Ihara continuous embedding
$\operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \hookrightarrow \widehat{GT}$ is an
isomorphism (i.e. surjective). This Lean statement formalizes the weaker abstract topological group
isomorphism `Nonempty (Field.absoluteGaloisGroup ℚ ≃ₜ* GrothendieckTeichmullerGroup)` rather than
surjectivity of the canonical embedding. -/
@[category research open, AMS 11 12 14 20]
theorem grothendieck_teichmuller_conjecture :
    Nonempty (Field.absoluteGaloisGroup ℚ ≃ₜ* GrothendieckTeichmullerGroup) := by
  sorry

end GrothendieckTeichmullerConjecture
