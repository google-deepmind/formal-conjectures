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
public import FormalConjectures.OpenQuantumProblems.«23»
public import FormalConjectures.OpenQuantumProblems.Belnap

@[expose] public section

/-!
# Zauner's conjecture

*References:*
- G. Zauner, *Quantum Designs: Foundations of a Noncommutative Design Theory*,
  PhD thesis, University of Vienna (1999).
- IQOQI Vienna Open Quantum Problems, problem 23, part 3:
  https://oqp.iqoqi.oeaw.ac.at/sic-povms-and-zauners-conjecture
- M. Appleby, S. T. Flammia, G. S. Kopp, *A Constructive Approach to Zauner's
  Conjecture via the Stark Conjectures*, arXiv:2501.03970 (2025),
  Theorems 1.46 and 7.19–7.21.
- D. Radchenko, C. Wheeler, *Real Quadratic Fields and Finite Quantum
  Dilogarithms I*, arXiv:2609.21892 (2026), §4.4 equation (39), Theorem 7,
  Remark 7.
- D. Radchenko, C. Wheeler, *Stark Units for Real Quadratic Fields and
  Reciprocity Laws*, 4 October 2026, §9.2 Proposition 7:
  https://www.danrad.net/papers/stark-reciprocity.pdf
- H. Khodaiemehr, *From Ghost SICs to SIC-POVMs: A Galois Reduction of Zauner's
  Conjecture*, arXiv:2611.01524 (2026).

## Mathematical problem

Zauner's conjecture asserts that in every dimension $d \ge 2$ there is a
Weyl--Heisenberg covariant SIC-POVM whose fiducial vector is invariant up to
phase under an order-three unitary that normalizes the Weyl--Heisenberg group.
Part 3 of problem 23 specifies the symmetry as a Clifford operator through its
action on the Weyl operators. The displacement permutation and the phases are
therefore part of the datum and are chosen before the fiducial vector. The
symplectic action used here is $(a,b) \mapsto (-b, a-b)$, which has order three
and is not the identity for $d \ge 2$.

### Equivalence of the free displacement phases to Appleby's fixed $[Z,0]$ convention

The `phase` field of `ZaunerSymmetry` is a character of the displacement group
$\mathbb{Z}_d \times \mathbb{Z}_d$ modulo the character induced by the symplectic
action. Any residual character twist is removed by conjugating the implementing
unitary $U$ by a Weyl displacement $D_{a_0,b_0}$, because a SIC fiducial has
$|\langle \psi | D_{a,b} \psi \rangle|^2 = 1/(d+1) \ne 0$ for all $(a,b)$:
the overlap phases force the extra character to vanish on the order-three
fixed displacement subgroup, and displacement conjugation then kills it on all
displacements. Hence quantifying existentially over `phase` is equivalent to
Appleby's fixed $[Z,0]$ Clifford representative (see arXiv:2501.03970), while
keeping the Clifford action independent of the fiducial vector.

### Status of the `research open` tags

Radchenko--Wheeler (arXiv:2609.21892, eq. (39), Theorem 7, Remark 7) give the
threefold symmetry $F_\gamma(z) = F_\gamma(\varepsilon z)$ of the Stark-unit
coefficients and construct $g_M$ satisfying the twisted ghost-SIC convolution
identity with conjugation at $-j-k, -j-l$. Their 4 October 2026 reciprocity
note, §9.2 Proposition 7 and the paragraph following it, supply the unitary
conjugates $\tau(E_{I,\varepsilon}(x)) = E_{I,\varepsilon}(x)^{-1}$ and claim
the ghost-to-SIC passage for that construction, giving $M^2$ equiangular lines
for $M \ge 4$ via [AFK25, Theorem 1.46]. Appleby--Flammia--Kopp
(arXiv:2501.03970, Theorems 7.19–7.21) identify the principal rank-one
Stark-unit construction with the Zauner conjugacy class conditionally on the
order-one abelian Stark conjecture and a special-value identity.
Khodaiemehr (arXiv:2611.01524, 1 November 2026) proves that no symmetry of the
SIC equations maps a ghost to a SIC; that no-go result does not rule out the
arithmetic Galois passage of the October note.

What remains unresolved for the strengthened statement formalized here is
whether the threefold symmetry of the RW26 Theorem 7 coefficients survives the
Galois conjugation and the chosen embedding in such a way that the resulting
fiducial carries the exact order-three Clifford datum of `ZaunerSymmetry` with
the fixed symplectic action $(a,b) \mapsto (-b, a-b)$. That applicability to
the fixed-action statement is not established by the cited sources, so
`zauner_conjecture` and `zauner_conjecture_power_of_two` retain the
`@[category research open]` tag.
-/

namespace ZaunerSIC

open FormalConjecturesForMathlib.SICInformationTheory
open OpenQuantumProblem23

universe u v

noncomputable section

/- ## The order-three Clifford action on displacement indices -/

/-- Residue modulo $d$ as a `Fin d` index. -/
def zmodToFin (d : ℕ) [NeZero d] (z : ZMod d) : Fin d := ⟨z.val, z.val_lt⟩

/-- A `Fin d` index as a residue modulo $d$. -/
def finToZmod (d : ℕ) (a : Fin d) : ZMod d := (a.val : ZMod d)

@[category API, AMS 15 47 81]
lemma zmodToFin_finToZmod (d : ℕ) [NeZero d] (a : Fin d) :
    zmodToFin d (finToZmod d a) = a := by
  ext
  simp [zmodToFin, finToZmod, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]

@[category API, AMS 15 47 81]
lemma finToZmod_zmodToFin (d : ℕ) [NeZero d] (z : ZMod d) :
    finToZmod d (zmodToFin d z) = z := by
  simp [finToZmod, zmodToFin]

/-- The symplectic action $(a,b) \mapsto (-b, a-b)$ on $ZMod d$ displacement indices. -/
def zaunerActZ (d : ℕ) (v : ZMod d × ZMod d) : ZMod d × ZMod d := (-v.2, v.1 - v.2)

@[category API, AMS 15 47 81]
lemma zaunerActZ_order3 (d : ℕ) (v : ZMod d × ZMod d) :
    zaunerActZ d (zaunerActZ d (zaunerActZ d v)) = v := by
  rcases v with ⟨a, b⟩
  simp [zaunerActZ]
  ring

/-- The order-three Clifford action on displacement indices in dimension $d$. -/
def zaunerAct (d : ℕ) [NeZero d] (v : Fin d × Fin d) : Fin d × Fin d :=
  let w := zaunerActZ d (finToZmod d v.1, finToZmod d v.2)
  (zmodToFin d w.1, zmodToFin d w.2)

@[category API, AMS 15 47 81]
lemma finToZmod_pair_injective (d : ℕ) [NeZero d] :
    Function.Injective (fun v : Fin d × Fin d => (finToZmod d v.1, finToZmod d v.2)) := by
  intro v w h
  have h1 : finToZmod d v.1 = finToZmod d w.1 := congrArg Prod.fst h
  have h2 : finToZmod d v.2 = finToZmod d w.2 := congrArg Prod.snd h
  apply Prod.ext
  · rw [← zmodToFin_finToZmod d v.1, ← zmodToFin_finToZmod d w.1, h1]
  · rw [← zmodToFin_finToZmod d v.2, ← zmodToFin_finToZmod d w.2, h2]

@[category API, AMS 15 47 81]
lemma zaunerAct_order3 (d : ℕ) [NeZero d] (v : Fin d × Fin d) :
    zaunerAct d (zaunerAct d (zaunerAct d v)) = v := by
  apply finToZmod_pair_injective d
  apply Prod.ext
  · simp [zaunerAct, zaunerActZ, finToZmod_zmodToFin]
  · simp [zaunerAct, zaunerActZ, finToZmod_zmodToFin]
    ring

@[category API, AMS 15 47 81]
lemma zmod_val_one (d : ℕ) [NeZero d] (hd : 2 ≤ d) : ZMod.val (1 : ZMod d) = 1 := by
  rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

@[category API, AMS 15 47 81]
lemma zaunerAct_one_zero (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    zaunerAct d ((⟨1, by omega⟩ : Fin d),
                   (⟨0, NeZero.pos d⟩ : Fin d)) =
      ((⟨0, NeZero.pos d⟩ : Fin d),
       (⟨1, by omega⟩ : Fin d)) := by
  ext <;> simp [zaunerAct, zaunerActZ, finToZmod, zmodToFin, zmod_val_one d hd]

/- ## The symmetry datum and Zauner's conjecture -/

/-- An order-three Clifford symmetry: a unitary implementing the fixed symplectic
    action on Weyl--Heisenberg displacements, with phases depending only on the
    displacement indices and not on the vector. -/
structure ZaunerSymmetry (d : ℕ) [NeZero d] where
  U : (Fin d → ℂ) → (Fin d → ℂ)
  isUnitary : ∀ x y : Fin d → ℂ,
    (∑ k : Fin d, star (x k) * y k) = ∑ k : Fin d, star (U x k) * U y k
  order_three : ∃ c : ℂ, c ≠ 0 ∧ ∀ x : Fin d → ℂ, U (U (U x)) = c • x
  phase : Fin d × Fin d → ℂ
  phase_ne_zero : ∀ v : Fin d × Fin d, phase v ≠ 0
  implements : ∀ (v : Fin d × Fin d) (x : Fin d → ℂ),
    U (D_ah d v.1 v.2 0 x) =
      phase v • D_ah d (zaunerAct d v).1 (zaunerAct d v).2 0 (U x)

/-- A Weyl--Heisenberg SIC fiducial fixed up to phase by a Clifford symmetry. -/
structure ZaunerFiducial (d : ℕ) [NeZero d] where
  ψ : Fin d → ℂ
  sic : IsSICPOVM d ψ
  sym : ZaunerSymmetry d
  fixed : ∃ c : ℂ, c ≠ 0 ∧ sym.U ψ = c • ψ

/-- Zauner's conjecture in dimension $d$: a Clifford-symmetric fiducial exists. -/
def ZaunerConjecture (d : ℕ) [NeZero d] : Prop :=
  Nonempty (ZaunerFiducial d)

/-- Weyl--Heisenberg covariant SIC existence. -/
def SICExists (d : ℕ) [NeZero d] : Prop :=
  SICPOVM_Exists d

/-- The identity map and every scalar multiple of it fail to implement the
    nontrivial symplectic action. In particular `U ≠ id` alone is not an
    additional weakening: a scalar cube root of unity is excluded as well. -/
@[category API, AMS 15 47 81]
theorem zaunerSymmetry_not_scalar (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (Z : ZaunerSymmetry d) (c : ℂ) (hU : ∀ x : Fin d → ℂ, Z.U x = c • x) : False := by
  rcases Z.order_three with ⟨ζ, hζ, h3⟩
  let e0 : Fin d → ℂ := fun k => if k = (0 : Fin d) then 1 else 0
  have hc : c ≠ 0 := by
    intro hc0
    have hx := h3 e0
    simp only [hU] at hx
    rw [hc0] at hx
    have hx0 := congrFun hx (0 : Fin d)
    simp [e0] at hx0
    exact hζ hx0.symm
  let oneF : Fin d := ⟨1, by omega⟩
  let zeroF : Fin d := ⟨0, NeZero.pos d⟩
  let v : Fin d × Fin d := (oneF, zeroF)
  have hD1 : D_ah d oneF zeroF 0 e0 zeroF = 0 := by
    unfold D_ah
    simp only [Fin.val_zero, pow_zero, one_mul]
    rw [iterate_X_d]
    rw [iterate_Z_d]
    simp only [zeroF, Nat.zero_mul, pow_zero, one_mul]
    dsimp [e0]
    have hne : shiftIdx d oneF.val (0 : Fin d) ≠ (0 : Fin d) := by
      intro h
      have hv := congrArg Fin.val h
      simp [shiftIdx, oneF] at hv
      omega
    simp [hne]
  have hk0 := congrFun (Z.implements v e0) zeroF
  dsimp [v] at hk0
  simp only [hU, Pi.smul_apply, smul_eq_mul] at hk0
  have hvact : zaunerAct d (oneF, zeroF) = (zeroF, oneF) := by
    dsimp [oneF, zeroF]
    exact zaunerAct_one_zero d hd
  rw [hvact] at hk0
  have hD2 : D_ah d zeroF oneF 0 (c • e0) zeroF = c := by
    rw [D_ah_zero_apply]
    simp [zeroF, e0, shiftIdx]
  rw [hD1, hD2] at hk0
  have hphase : Z.phase (oneF, zeroF) ≠ 0 := by
    simpa [v] using Z.phase_ne_zero v
  exact (mul_ne_zero hphase hc) (by simpa [mul_comm] using hk0.symm)

/-- Clifford-symmetric SIC existence implies ordinary SIC existence, using the
    shared `OpenQuantumProblem23.HasSICPOVM` predicate. -/
@[category API, AMS 15 47 81]
theorem zaunerConjecture_implies_hasSICPOVM (d : ℕ) [NeZero d] :
    ZaunerConjecture d → OpenQuantumProblem23.HasSICPOVM d := by
  rintro ⟨fid⟩
  exact sicPOVM_Exists_to_hasSICFamilyViaWH d ⟨fid.ψ, fid.sic⟩

/-- In dimension $2^n$, the SIC family obtained from `ZaunerConjecture` is
    indexed by the classical Belnap $WH(2)^n$ orbit, whose cardinality
    `(mlOrbit n).card = (2 ^ n) ^ 2` matches the SIC index set. -/
@[category API, AMS 15 47 81]
theorem zaunerConjecture_power_of_two_hasSICPOVM_on_belnap_orbit (n : ℕ)
    [NeZero (2 ^ n)] (h : ZaunerConjecture (2 ^ n)) :
    ∃ Φ : (mlOrbit n) → OpenQuantumProblem23.StateVector (2 ^ n),
      (∀ s, OpenQuantumProblem23.IsNormalized (Φ s)) ∧
      (∀ ⦃s t : mlOrbit n⦄, s ≠ t →
        OpenQuantumProblem23.overlapSq (Φ s) (Φ t) =
          OpenQuantumProblem23.sicOverlapSq (2 ^ n)) := by
  rcases zaunerConjecture_implies_hasSICPOVM (2 ^ n) h with ⟨Ψ, hnorm, hconst⟩
  refine ⟨fun s => Ψ (belnapOrbitEquivSIC n s), ?_, ?_⟩
  · intro s
    exact hnorm (belnapOrbitEquivSIC n s)
  · intro s t hst
    exact hconst (fun heq => hst ((belnapOrbitEquivSIC n).injective heq))

/- ## Open conjectures -/

/-- **Zauner's conjecture.** In every dimension $d \ge 2$ there is a
    Weyl--Heisenberg covariant SIC-POVM with an order-three Clifford symmetry. -/
@[category research open, question, AMS 15 47 81]
theorem zauner_conjecture : ∀ d : ℕ, 2 ≤ d → ∀ [NeZero d], ZaunerConjecture d := by
  sorry

/-- The $2^n$-dimensional cyclic Weyl--Heisenberg case of Zauner's conjecture. -/
@[category research open, question, AMS 15 47 81]
theorem zauner_conjecture_power_of_two : ∀ n : ℕ, 1 ≤ n → ZaunerConjecture (2 ^ n) := by
  sorry

end

end ZaunerSIC

end
