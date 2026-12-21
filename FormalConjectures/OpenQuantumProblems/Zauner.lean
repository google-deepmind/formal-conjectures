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

@[expose] public section

/-!
# Zauner's conjecture

*References:*
- G. Zauner, *Quantum Designs: Foundations of a Noncommutative Design Theory*,
  PhD thesis, University of Vienna (1999).
- IQOQI Vienna Open Quantum Problems, problem 23, part 3:
  https://oqp.iqoqi.oeaw.ac.at/sic-povms-and-zauners-conjecture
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

## Reusable multilattice

The Belnap multilattice API below is retained because it realizes the
$WH(2)^n$ orbit of a fiducial and its constant join-inner product unconditionally.
It is separated from the conjecture: an arbitrary equivalence of index types
does not give an intertwining map, since $(ZMod 2)^n$ and $(ZMod 2^n)^2$ have
different exponents for $n \ge 2$. The embedding conjecture is not stated.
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

/- ## The Belnap multilattice, retained as unconditional API -/

/-- The Belnap four-valued carrier $\{N, T, F, B\}$. -/
inductive Belnap : Type where
  | N | T | F | B
  deriving DecidableEq, Repr, Inhabited

instance : Fintype Belnap where
  elems := {Belnap.N, Belnap.T, Belnap.F, Belnap.B}
  complete := fun x => by cases x <;> simp [Finset.mem_insert]

/-- Evidence count on one Belnap register. -/
def evidence (v : Belnap) : ℕ :=
  match v with
  | .B => 2 | .T => 1 | .F => 1 | .N => 0

/-- Join in the approximation order on Belnap values. -/
def joinB (a b : Belnap) : Belnap :=
  match a, b with
  | .B, _ | _, .B => .B
  | .N, x | x, .N => x
  | .T, .F | .F, .T => .B
  | .T, .T => .T
  | .F, .F => .F

/-- The multilattice state space $(\mathrm{Belnap})^n$. -/
abbrev MLState (n : ℕ) : Type := Fin n → Belnap

/-- The multilattice fiducial: the all-`B` word. -/
def mlFiducial (n : ℕ) : MLState n := fun _ => Belnap.B

/-- Weyl--Heisenberg displacement indices for one qubit. -/
abbrev WHIdx2 : Type := ZMod 2 × ZMod 2

/-- Weyl--Heisenberg displacement indices for $n$ qubits. -/
abbrev WHIdx (n : ℕ) : Type := Fin n → WHIdx2

/-- The faithful $WH(2)$ action on one Belnap value. -/
def wh2Act (d : WHIdx2) (v : Belnap) : Belnap :=
  match d with
  | (0, 0) => v
  | (1, 0) =>
    match v with
    | Belnap.N => Belnap.F
    | Belnap.T => Belnap.B
    | Belnap.F => Belnap.N
    | Belnap.B => Belnap.T
  | (0, 1) =>
    match v with
    | Belnap.N => Belnap.T
    | Belnap.T => Belnap.N
    | Belnap.F => Belnap.B
    | Belnap.B => Belnap.F
  | (1, 1) =>
    match v with
    | Belnap.N => Belnap.B
    | Belnap.T => Belnap.F
    | Belnap.F => Belnap.T
    | Belnap.B => Belnap.N

/-- The $WH(2)^n$ action on multilattice states, componentwise. -/
def whAct {n : ℕ} (g : WHIdx n) (s : MLState n) : MLState n :=
  fun i => wh2Act (g i) (s i)

/-- The join-based Frobenius inner product on multilattice states. -/
def frobInner {n : ℕ} (s t : MLState n) : ℕ :=
  ∑ i : Fin n, evidence (joinB (s i) (t i))

/-- The $WH(2)^n$ orbit of the all-`B` fiducial. -/
def mlOrbit (n : ℕ) : Finset (MLState n) :=
  (Finset.univ : Finset (WHIdx n)).image (fun g => whAct g (mlFiducial n))

@[category API, AMS 15 47 81]
theorem joinB_B (x : Belnap) : joinB Belnap.B x = Belnap.B := by
  cases x <;> rfl

@[category API, AMS 15 47 81]
theorem frobInner_fiducial_constant {n : ℕ} (g : WHIdx n) :
    frobInner (mlFiducial n) (whAct g (mlFiducial n)) = 2 * n := by
  have hev : ∀ i : Fin n,
      evidence (joinB Belnap.B (wh2Act (g i) Belnap.B)) = 2 := by
    intro i
    rw [joinB_B]
    rfl
  calc
    frobInner (mlFiducial n) (whAct g (mlFiducial n))
        = ∑ i : Fin n, evidence (joinB Belnap.B (wh2Act (g i) Belnap.B)) := rfl
    _ = ∑ _i : Fin n, 2 := Finset.sum_congr rfl fun i _ => hev i
    _ = 2 * n := by simp [Finset.sum_const, Finset.card_univ]; ring

@[category API, AMS 15 47 81]
theorem wh2_orbit_of_B :
    (Finset.univ : Finset WHIdx2).image (fun d => wh2Act d Belnap.B) =
    (Finset.univ : Finset Belnap) := by
  decide

@[category API, AMS 15 47 81]
theorem whAct_injective_on_B {a b : WHIdx2}
    (h : wh2Act a Belnap.B = wh2Act b Belnap.B) : a = b := by
  have h_all : ∀ (x y : WHIdx2), wh2Act x Belnap.B = wh2Act y Belnap.B → x = y := by
    decide
  exact h_all a b h

@[category API, AMS 15 47 81]
theorem mlOrbit_card (n : ℕ) : (mlOrbit n).card = 4 ^ n := by
  have hinj : Function.Injective (fun (g : WHIdx n) => whAct g (mlFiducial n)) := by
    intro g h heq
    ext i
    · have hval : wh2Act (g i) Belnap.B = wh2Act (h i) Belnap.B := by
        simpa [whAct, mlFiducial] using congr_fun heq i
      exact congrArg Prod.fst (whAct_injective_on_B hval)
    · have hval : wh2Act (g i) Belnap.B = wh2Act (h i) Belnap.B := by
        simpa [whAct, mlFiducial] using congr_fun heq i
      exact congrArg Prod.snd (whAct_injective_on_B hval)
  have hWHcard : Fintype.card (WHIdx n) = 4 ^ n := by
    simp [WHIdx, WHIdx2, Fintype.card_fin]
  calc
    (mlOrbit n).card
        = Fintype.card (WHIdx n) :=
          Finset.card_image_of_injective (Finset.univ : Finset (WHIdx n)) hinj
    _ = 4 ^ n := hWHcard

/-- Componentwise addition on one-qubit Weyl--Heisenberg indices. -/
def pairAdd (a b : WHIdx2) : WHIdx2 := (a.1 + b.1, a.2 + b.2)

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
