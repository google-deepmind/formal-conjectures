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
# The Belnap multilattice and the classical Weyl--Heisenberg orbit

*References:*
- IQOQI Vienna Open Quantum Problems, problem 23:
  https://oqp.iqoqi.oeaw.ac.at/sic-povms-and-zauners-conjecture
- G. Zauner, *Quantum Designs: Foundations of a Noncommutative Design Theory*,
  PhD thesis, University of Vienna (1999).

The Belnap carrier $\\{N, T, F, B\\}$ carries the $WH(2)^n$ action on
$(\mathrm{Belnap})^n$. The orbit of the all-$B$ fiducial has $4^n = (2^n)^2$
elements and constant join-inner product $2n$. This is the classical
index carrier for a Weyl--Heisenberg covariant SIC-POVM in dimension $2^n$:
a SIC family in that dimension has $(2^n)^2$ vectors with constant pairwise
squared overlap. The index equivalence `belnapOrbitEquivSIC` realizes that
carrier without asserting a group isomorphism between $(ZMod 2)^n$ and
$(ZMod (2^n))^2$, whose exponents differ for $n \ge 2$.
-/

namespace ZaunerSIC

/-- The Belnap four-valued carrier $\\{N, T, F, B\\}$. -/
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

/-- The classical orbit has exactly the index count of a SIC-POVM in dimension $2^n$. -/
@[category API, AMS 15 47 81]
theorem mlOrbit_card_sic (n : ℕ) : (mlOrbit n).card = (2 ^ n) ^ 2 := by
  rw [mlOrbit_card]
  rw [show (2 ^ n) ^ 2 = 2 ^ n * 2 ^ n by ring]
  rw [← mul_pow]
  norm_num

/-- The Belnap orbit supplies the $(2^n)^2$-element index set of a SIC family
    in dimension $2^n$. -/
noncomputable def belnapOrbitEquivSIC (n : ℕ) : (mlOrbit n) ≃ Fin ((2 ^ n) ^ 2) :=
  Fintype.equivOfCardEq (by simp [mlOrbit_card_sic])

end ZaunerSIC
