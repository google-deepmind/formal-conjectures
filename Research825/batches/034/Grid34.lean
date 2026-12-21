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
import Std

/-! Signed dependences of binary subgrids with two checkerboard translates. -/
namespace Grid34

variable {n : Nat}

def parity (b : Fin n → Bool) : Bool :=
  (List.ofFn b).foldr Bool.xor false

def flip (b : Fin n → Bool) (i j : Fin n) : Bool :=
  if j = i then !(b j) else b j

theorem flipParity (b : Fin n → Bool) (i : Fin n) :
    parity (flip b i) = !(parity b) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp [parity, List.ofFn_succ, flip, Fin.succ_ne_zero]
    | succ i =>
      have t := ih (fun j => b j.succ) i
      unfold parity at *
      simp [List.ofFn_succ, flip, Ne.symm (Fin.succ_ne_zero i)]
      unfold flip at t
      simp only [t, Bool.xor_not]

theorem reverseParity (b : Fin n → Bool) :
    parity (fun i => !(b i)) = (parity b ^^ decide (n%2 = 1)) := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    have t := ih (fun j => b j.succ)
    have h : decide ((n+1)%2 = 1) = !(decide (n%2 = 1)) := by
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    unfold parity at *
    rw [h, List.ofFn_succ, List.ofFn_succ, List.foldr_cons, List.foldr_cons, t]
    generalize (List.ofFn (fun j => b j.succ)).foldr Bool.xor false = a
    cases b 0 <;> cases a <;> cases decide (n%2 = 1) <;> rfl

variable {V : Type} [Zero V] [Neg V] [Add V]

/-- A nonempty sum of strictly positive multiples of allowed vectors. -/
inductive Cone (R : V → V → Prop) (A : V → Prop) : V → Prop
  | ray {x y} : A x → R x y → Cone R A y
  | join {x y} : Cone R A x → Cone R A y → Cone R A (x + y)

/-- P is the strict positive side of a homogeneous separating cut. -/
structure Cut (R : V → V → Prop) (P : V → Prop) : Prop where
  zero : ¬ P 0
  ray : ∀ {x y}, P x → R x y → P y
  add : ∀ {x y}, P x → P y → P (x + y)

variable {R : V → V → Prop} {A B P : V → Prop}

omit [Neg V] in
theorem positive (c : Cut R P) (h : ∀ x, A x → P x)
    {v : V} (hv : Cone R A v) : P v := by
  induction hv with
  | ray ha hr => exact c.ray (h _ ha) hr
  | join _ _ hx hy => exact c.add hx hy

structure Reflects (R : V → V → Prop) : Prop where
  zero : -(0 : V) = 0
  add : ∀ x y : V, -(x+y) = -x + -y
  ray : ∀ {x y}, R x y → R (-x) (-y)

theorem reflectCone (r : Reflects R) (h : ∀ x, A x → B (-x))
    {v : V} (hv : Cone R A v) : Cone R B (-v) := by
  induction hv with
  | ray ha hr => exact .ray (h _ ha) (r.ray hr)
  | join _ _ hx hy => rw [r.add]; exact .join hx hy

variable (e : Fin n → Bool → V) (d : Bool → V)

def gen (b : Fin n → Bool) (t : Bool) (v : V) : Prop :=
  (∃ i, e i (b i) = v) ∨ d t = v

/-- Two copies indexed by t. Copy t accepts b exactly when its parity differs from t.
Every rejected point strictly dominates all accepted points under one cut.
We retain only its comparisons with neighbors and with its other copy. -/
def Faces (R : V → V → Prop) : Prop :=
  ∀ (b : Fin n → Bool) (t : Bool), parity b = t →
    ∃ P, Cut R P ∧
      (∀ i, parity (flip b i) ≠ t → P (e i (b i))) ∧
      (parity b ≠ (!t) → P (d t))

omit [Neg V] in
theorem incompatible (f : Faces e d R) {b : Fin n → Bool} {t : Bool}
    (dep : Cone R (gen e d b t) 0) : parity b ≠ t := by
  intro eq
  obtain ⟨P, c, edges, other⟩ := f b t eq
  apply c.zero
  refine positive c ?_ dep
  rintro v (⟨i,rfl⟩ | rfl)
  · apply edges
    simp [flipParity, eq]
  · apply other
    simp [eq]

theorem evenIndependent (even : n%2 = 0) (f : Faces e d R) (r : Reflects R)
    (he : ∀ i t, -(e i t) = e i (!t)) (hd : ∀ t, -(d t) = d (!t))
    (b : Fin n → Bool) (t : Bool) : ¬ Cone R (gen e d b t) 0 := by
  intro dep
  have bad := incompatible e d f dep
  have rev : Cone R (gen e d (fun i => !(b i)) (!t)) (-0) := by
    refine reflectCone r ?_ dep
    rintro v (⟨i,rfl⟩ | rfl)
    · exact .inl ⟨i, (he i (b i)).symm⟩
    · exact .inr (hd t).symm
  rw [r.zero] at rev
  have bad' := incompatible e d f rev
  rw [reverseParity] at bad'
  simp [even] at bad'
  cases t <;> simp_all

omit [Neg V] in
theorem noMissingEdge (f : Faces e d R) (b : Fin n → Bool) (t : Bool)
    (j : Fin n) : ¬ Cone R (fun v =>
      (∃ i, i ≠ j ∧ e i (b i) = v) ∨ d t = v) 0 := by
  intro dep
  have restrictTo (c : Fin n → Bool) (agree : ∀ i, i ≠ j → c i = b i) :
      parity c ≠ t := by
    apply incompatible e d f (b := c) (t := t)
    have lift {v : V} (hv : Cone R (fun v =>
        (∃ i, i ≠ j ∧ e i (b i) = v) ∨ d t = v) v) :
        Cone R (gen e d c t) v := by
      induction hv with
      | ray ha hr =>
        refine Cone.ray ?_ hr
        rcases ha with ⟨i,hi,h⟩ | h
        · exact .inl ⟨i, by rw [agree i hi, h]⟩
        · exact .inr h
      | join _ _ hx hy => exact .join hx hy
    exact lift dep
  have h := restrictTo b (by intros; rfl)
  have h' := restrictTo (flip b j) (by intro i hi; simp [flip,hi])
  rw [flipParity] at h'
  cases t <;> simp_all

omit [Neg V] in
theorem twoCopies [Sub V] (w : (Fin n → Bool) → Bool → V)
    (C : V → Prop)
    (shatter : ∀ b t, C (w b t) ↔ parity b ≠ t)
    (sep : ∀ b t, ¬ C (w b t) → ∃ P, Cut R P ∧
        ∀ a s, C (w a s) → P (w b t - w a s))
    (edge : ∀ b t i, w b t - w (flip b i) t = e i (b i))
    (shift : ∀ b t, w b t - w b (!t) = d t) :
    Faces e d R := by
  intro b t ht
  obtain ⟨P,cut,gt⟩ := sep b t (fun h => (shatter b t).mp h ht)
  refine ⟨P,cut,?_,?_⟩
  · intro i hi
    rw [← edge b t i]
    exact gt _ _ ((shatter _ _).mpr hi)
  · intro hi
    rw [← shift b t]
    exact gt _ _ ((shatter _ _).mpr hi)

omit [Neg V] in
theorem allEdges (f : Faces e d R) (b : Fin n → Bool) :
    ¬ Cone R (fun v => ∃ i, e i (b i) = v) 0 := by
  intro dep
  obtain ⟨P,cut,edges,_⟩ := f b (parity b) rfl
  apply cut.zero
  refine positive cut ?_ dep
  rintro v ⟨i,rfl⟩
  apply edges
  simp [flipParity]

#print axioms allEdges
#print axioms flipParity
#print axioms reverseParity
#print axioms positive
#print axioms reflectCone
#print axioms incompatible
#print axioms evenIndependent
#print axioms noMissingEdge
#print axioms twoCopies
end Grid34
