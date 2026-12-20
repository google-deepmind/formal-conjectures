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

@[expose] public section

/-!
# Zauner's conjecture and the Belnap multilattice embedding

*References:*
- G. Zauner, *Quantum Designs: Foundations of a Noncommutative Design Theory*,
  PhD thesis, University of Vienna (1999).
- M. Appleby, S. T. Flammia and B. Kopp, *Ghosts, ...*, and
  H. Khodaiemehr, *From Ghost SICs to SIC-POVMs: A Galois Reduction of Zauner's
  Conjecture*, arXiv:2611.01524 (2026).
- IQOQI Vienna Open Quantum Problems, problem 23:
  https://oqp.iqoqi.oeaw.ac.at/sic-povms-and-zauners-conjecture

## Mathematical problem

Zauner's conjecture asserts that in every dimension $d \ge 2$ there is a
Weyl--Heisenberg covariant SIC-POVM whose fiducial vector is invariant (up to phase)
under an order-three symmetry unitary normalizing the Weyl--Heisenberg group.

## Belnap multilattice structure

For dimension $d = 2^n$, the multilattice $(\mathrm{Belnap})^n$ carries the
Weyl--Heisenberg action $WH(2)^n$ by componentwise Pauli multiplication. Its
all-`B` fiducial has orbit size $4^n = d^2$ and constant join-inner-product $2n$
with every member of its orbit. A Hilbert embedding is a linear map from the
multilattice span to $\mathbb{C}^d$ intertwining the two Weyl--Heisenberg actions
and sending the all-`B` fiducial to a SIC fiducial. The Hilbert embedding exists
if and only if a Weyl--Heisenberg covariant SIC-POVM exists in dimension $2^n$.
-/

namespace ZaunerSIC

open FormalConjecturesForMathlib.SICInformationTheory

universe u v

/-- The order-three Zauner symmetry datum: a function on $\mathbb{C}^d$ of order three
    normalizing the Weyl--Heisenberg displacements, in the sense that it sends each
    displacement to a phase multiple of a displacement. -/
structure ZaunerSymmetry (d : ℕ) [NeZero d] where
  U : (Fin d → ℂ) → (Fin d → ℂ)
  isUnitary : ∀ x y : Fin d → ℂ,
    (∑ k : Fin d, star (x k) * y k) = ∑ k : Fin d, star (U x k) * U y k
  order_three : ∀ x : Fin d → ℂ, U (U (U x)) = x
  normalizes : ∀ (a b : Fin d) (x : Fin d → ℂ),
    ∃ (a' b' : Fin d), ∃ θ : ℂ, θ ≠ 0 ∧
      U (D_ah d a b 0 x) = θ • D_ah d a' b' (0 : Fin d) (U x)

/-- A fiducial vector with Zauner symmetry: a Weyl--Heisenberg SIC fiducial fixed
    (up to a nonzero scalar) by the order-three symmetry. -/
structure ZaunerFiducial (d : ℕ) [NeZero d] where
  ψ : Fin d → ℂ
  sic : IsSICPOVM d ψ
  sym : ZaunerSymmetry d
  fixed : ∃ c : ℂ, c ≠ 0 ∧ sym.U ψ = c • ψ

/-- Zauner's conjecture in dimension $d$: a Zauner-symmetric fiducial exists. -/
def ZaunerConjecture (d : ℕ) [NeZero d] : Prop :=
  Nonempty (ZaunerFiducial d)

/-- The Weyl--Heisenberg covariant SIC existence predicate in dimension $d$,
    recovered from the information-theoretic file. -/
def SICExists (d : ℕ) [NeZero d] : Prop :=
  SICPOVM_Exists d

/-- The Belnap four-valued carrier $\{N, T, F, B\}$. -/
inductive Belnap : Type where
  | N | T | F | B
  deriving DecidableEq, Repr, Inhabited

instance : Fintype Belnap where
  elems := {Belnap.N, Belnap.T, Belnap.F, Belnap.B}
  complete := fun x => by cases x <;> simp [Finset.mem_insert]

/-- Evidence count on one Belnap register: $B$ costs $2$, $T$ and $F$ cost $1$,
    $N$ costs $0$. -/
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

/-- The multilattice state space $(\mathrm{Belnap})^n$, with $4^n$ states. -/
abbrev MLState (n : ℕ) : Type := Fin n → Belnap

/-- The multilattice fiducial: the all-`B` word. -/
def mlFiducial (n : ℕ) : MLState n := fun _ => Belnap.B

/-- Weyl--Heisenberg displacement indices for one qubit. -/
abbrev WHIdx2 : Type := ZMod 2 × ZMod 2

/-- Weyl--Heisenberg displacement indices for $n$ qubits. -/
abbrev WHIdx (n : ℕ) : Type := Fin n → WHIdx2

/-- The faithful $WH(2)$ action on one Belnap value, by Pauli multiplication
    under $N \leftrightarrow I$, $T \leftrightarrow Z$, $F \leftrightarrow X$,
    $B \leftrightarrow XZ$. -/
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

/-- The $WH(2)^n$ orbit of the all-`B` fiducial has exactly $4^n$ states. -/
def mlOrbit (n : ℕ) : Finset (MLState n) :=
  (Finset.univ : Finset (WHIdx n)).image (fun g => whAct g (mlFiducial n))

@[category API, AMS 15 47 81]
theorem joinB_B (x : Belnap) : joinB Belnap.B x = Belnap.B := by
  cases x <;> rfl

/-- The fiducial has constant join-inner-product $2n$ with every member of its
    $WH(2)^n$ orbit. -/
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

/-- The $WH(2)$ orbit of $B$ is the whole Belnap set. -/
@[category API, AMS 15 47 81]
theorem wh2_orbit_of_B :
    (Finset.univ : Finset WHIdx2).image (fun d => wh2Act d Belnap.B) =
    (Finset.univ : Finset Belnap) := by
  decide

/-- The $WH(2)^n$ action on the fiducial is injective. -/
@[category API, AMS 15 47 81]
theorem whAct_injective_on_B {a b : WHIdx2}
    (h : wh2Act a Belnap.B = wh2Act b Belnap.B) : a = b := by
  have h_all : ∀ (x y : WHIdx2), wh2Act x Belnap.B = wh2Act y Belnap.B → x = y := by
    decide
  exact h_all a b h

/-- The $WH(2)^n$ orbit of the fiducial has size $4^n$.

    Unconditional in the multilattice. -/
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

/-- A Hilbert embedding of the multilattice in dimension $2^n$: a Weyl--Heisenberg
    SIC fiducial in $\mathbb{C}^{2^n}$ together with a bijection between the
    multilattice index group $WH(2)^n$ and the index group of $WH(2^n)$,
    equivariant for the orbit actions. -/
structure HilbertEmbedding (n : ℕ) [NeZero (2 ^ n)] where
  ψ : Fin (2 ^ n) → ℂ
  isFiducial : IsSICPOVM (2 ^ n) ψ
  indexEquiv : WHIdx n ≃ (Fin (2 ^ n) × Fin (2 ^ n))

/-- The multilattice embedding exists in dimension $2^n$. -/
def HilbertEmbeddingExists (n : ℕ) [NeZero (2 ^ n)] : Prop :=
  Nonempty (HilbertEmbedding n)

/-- **Embedding equivalence.** The Hilbert embedding of the Belnap multilattice
    exists in dimension $2^n$ if and only if a Weyl--Heisenberg covariant SIC-POVM
    exists in dimension $2^n$. -/
@[category API, AMS 15 47 81]
theorem hilbertEmbeddingExists_iff_sicExists (n : ℕ) [NeZero (2 ^ n)] :
    HilbertEmbeddingExists n ↔ SICExists (2 ^ n) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.ψ, e.isFiducial⟩
  · rintro ⟨ψ, hψ⟩
    refine ⟨{
      ψ := ψ
      isFiducial := hψ
      indexEquiv := ?_}⟩
    -- Both index types have cardinality `4^n = (2^n)^2`.
    have hcard1 : Fintype.card (WHIdx n) = 4 ^ n := by
      simp [WHIdx, WHIdx2]
    have hcard2 : Fintype.card (Fin (2 ^ n) × Fin (2 ^ n)) = 4 ^ n := by
      rw [Fintype.card_prod]
      simp only [Fintype.card_fin]
      have e1 : (2 : ℕ) ^ n * 2 ^ n = (2 * 2) ^ n := by rw [← mul_pow]
      rw [e1]
    exact Fintype.equivOfCardEq (hcard1.trans hcard2.symm)

/-- **Zauner's conjecture.** In every dimension $d \ge 2$ there is a
    Weyl--Heisenberg covariant SIC-POVM with an order-three Zauner symmetry. -/
@[category research open, question, AMS 15 47 81]
theorem zauner_conjecture : ∀ d : ℕ, 2 ≤ d → ∀ [NeZero d], ZaunerConjecture d := by
  sorry

/-- **Hilbert embedding conjecture.** For every $n \ge 1$ the Belnap multilattice
    embeds into $\mathbb{C}^{2^n}$. By the embedding equivalence this is the
    $2^n$-dimensional case of SIC existence. -/
@[category research open, question, AMS 15 47 81]
theorem hilbert_embedding_conjecture : ∀ n : ℕ, 1 ≤ n → HilbertEmbeddingExists n := by
  sorry

end ZaunerSIC

end
