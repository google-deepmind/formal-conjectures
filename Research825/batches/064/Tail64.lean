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

namespace Tail64

abbrev Seq := Nat → Nat
abbrev PredN := Nat → Prop

def Later (P : PredN) := ∃ N, ∀ n, N ≤ n → P n
def Often (P : PredN) := ∀ N, ∃ n, N ≤ n ∧ P n
def Record (g : Seq) (b n : Nat) := ∀ i, b ≤ i → i < n → g i < g n
def Unbounded (g : Seq) := ∀ B, ∃ j, B < g j
def Transfer (g : Seq) (P : PredN) :=
  ∀ i j, i ≤ j → g j ≤ g i → P j → P i

variable {g : Seq} {P Q : PredN} {b n : Nat}

theorem leader (g : Seq) (h : b ≤ n) :
    ∃ i, b ≤ i ∧ i ≤ n ∧ Record g b i ∧ g n ≤ g i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    by_cases z : ∃ j, b ≤ j ∧ j < n ∧ g n ≤ g j
    · obtain ⟨j,bj,jn,gn⟩ := z
      obtain ⟨i,bi,ij,r,v⟩ := ih j jn bj
      exact ⟨i,bi,by omega,r,by omega⟩
    · refine ⟨n,h,Nat.le_refl _,?_,Nat.le_refl _⟩
      intro i bi isn
      by_cases d : g i < g n
      · exact d
      · exact False.elim (z ⟨i,bi,isn,by omega⟩)

theorem fixedStart (h : Transfer g P) (b : Nat) :
    (∀ n, b ≤ n → ¬P n) ↔ (∀ n, b ≤ n → Record g b n → ¬P n) := by
  constructor
  · exact fun a n bn _ => a n bn
  · intro a n bn p
    obtain ⟨i,bi,j,r,d⟩ := leader g bn
    exact a i bi r (h i n j d p)

theorem barrier (u : Unbounded g) (N : Nat) :
    ∃ j, ∀ i, i < N → g i < g j := by
  induction N with
  | zero => exact ⟨0,fun _ h => by omega⟩
  | succ N ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨j,hj⟩ := u (g m + g N)
    refine ⟨j,?_⟩
    intro i hi
    by_cases z : i < N
    · have := hm i z
      omega
    · rw [show i=N by omega]
      omega

theorem globalLeader (g : Seq) (n : Nat) :
    ∃ i, i ≤ n ∧ Record g 0 i ∧ ∀ j, j ≤ n → g j ≤ g i := by
  induction n with
  | zero =>
    refine ⟨0,Nat.le_refl _,fun _ _ h => by omega,?_⟩
    intro j h
    rw [show j=0 by omega]
    exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨i,l,r,v⟩ := ih
    by_cases h : g (n+1) ≤ g i
    · refine ⟨i,by omega,r,?_⟩
      intro j jn
      by_cases z : j ≤ n
      · exact v j z
      · rw [show j=n+1 by omega]
        exact h
    · refine ⟨n+1,Nat.le_refl _,?_,?_⟩
      · intro j _ jn
        have := v j (by omega)
        omega
      · intro j jn
        by_cases z : j ≤ n
        · have := v j z
          omega
        · rw [show j=n+1 by omega]
          exact Nat.le_refl _

theorem oftenRecord (u : Unbounded g) (h : Transfer g P) :
    Often P ↔ Often (fun n => Record g 0 n ∧ P n) := by
  constructor
  · intro a N
    obtain ⟨j,z⟩ := barrier u N
    obtain ⟨n,jn,p⟩ := a j
    obtain ⟨i,l,r,v⟩ := globalLeader g n
    refine ⟨i,?_,r,h i n l (v n (Nat.le_refl _)) p⟩
    have := v j jn
    by_cases lt : i < N
    · have l := z i lt
      omega
    · omega
  · intro a N
    obtain ⟨i,hN,_,p⟩ := a N
    exact ⟨i,hN,p⟩

theorem notOften : ¬ Often P ↔ Later (fun n => ¬P n) := by
  classical
  constructor
  · intro a
    apply Classical.byContradiction
    intro z
    apply a
    intro N
    apply Classical.byContradiction
    intro b
    exact z ⟨N,fun i h p => b ⟨i,h,p⟩⟩
  · rintro ⟨N,h⟩ a
    obtain ⟨i,l,p⟩ := a N
    exact h i l p

theorem laterRecord (u : Unbounded g) (h : Transfer g P) :
    Later (fun i => ¬P i) ↔ Later (fun i => Record g 0 i → ¬P i) := by
  rw [← notOften, oftenRecord u h,notOften]
  simp only [not_and]

theorem conflict (e : Later P) (f : Often Q) (h : ∀ i, P i → Q i → False) : False := by
  obtain ⟨N,hN⟩ := e
  obtain ⟨i,l,q⟩ := f N
  exact h i (hN i l) q

variable {A : Type} [LT A] [LE A] {r : Nat → A} {one G : A}

/-- The two clauses use independent thresholds on opposite sides of one. -/
def LimsupOne (r : Nat → A) (one : A) :=
  (∀ a, one < a → Later (fun n => r n ≤ a)) ∧
  (∀ a, a < one → Often (fun n => a ≤ r n))

def Granville (r : Nat → A) (G : A) := ∀ b, b < G → Often (fun n => b ≤ r n)
def Bounded (r : Nat → A) := ∃ a, Later (fun n => r n ≤ a)
def Strict (r : Nat → A) (one : A) := ∀ i, 4 ≤ i → r i < one

theorem boundedOfLimit (h : LimsupOne r one) {a} (ha : one < a) : Bounded r :=
  ⟨a,h.1 a ha⟩

theorem boundedOfStrict (h : Strict r one) (weak : ∀ x : A, x < one → x ≤ one) :
    Bounded r := ⟨one,4,fun i hi => weak _ (h i hi)⟩

theorem conflictLimit (h : LimsupOne r one) (f : Granville r G)
    {a b : A} (ha : one < a) (hb : b < G) (hab : a < b)
    (sep : ∀ x : A, a < b → x ≤ a → b ≤ x → False) : False :=
  conflict (h.1 a ha) (f b hb) (fun _ => sep _ hab)

theorem conflictStrict (h : Strict r one) (f : Granville r G) (lt : one < G)
    (sep : ∀ x : A, x < one → one ≤ x → False) : False :=
  conflict (P := fun i => r i < one) ⟨4,h⟩ (f one lt) (fun _ => sep _)

omit [LE A] in
theorem recordStrict (h : Transfer g (fun n => ¬ r n < one)) :
    Strict r one ↔ (∀ i, 4 ≤ i → Record g 4 i → r i < one) := by
  classical
  simpa [Strict] using fixedStart h 4

theorem recordGranville (u : Unbounded g)
    (h : ∀ a : A, Transfer g (fun n => a ≤ r n)) :
    Granville r G ↔ ∀ b, b < G → Often (fun n => Record g 0 n ∧ b ≤ r n) := by
  constructor
  · intro j b l
    exact (oftenRecord u (h b)).mp (j b l)
  · intro j b l
    exact (oftenRecord u (h b)).mpr (j b l)

omit [LT A] in
theorem upperRecord (u : Unbounded g) (a : A)
    (h : Transfer g (fun n => ¬ r n ≤ a)) :
    Later (fun i => r i ≤ a) ↔ Later (fun i => Record g 0 i → r i ≤ a) := by
  classical
  simpa using laterRecord u h

omit [LT A] in
theorem recordBigO (u : Unbounded g)
    (h : ∀ a : A, Transfer g (fun n => ¬ r n ≤ a)) :
    Bounded r ↔ ∃ a, Later (fun i => Record g 0 i → r i ≤ a) := by
  constructor
  · rintro ⟨a,j⟩
    exact ⟨a,(upperRecord u a (h a)).mp j⟩
  · rintro ⟨a,j⟩
    exact ⟨a,(upperRecord u a (h a)).mpr j⟩

theorem recordLimit (u : Unbounded g)
    (h : ∀ a : A, Transfer g (fun n => ¬ r n ≤ a))
    (l : ∀ a : A, Transfer g (fun n => a ≤ r n)) :
    LimsupOne r one ↔
      (∀ a, one < a → Later (fun i => Record g 0 i → r i ≤ a)) ∧
      (∀ b, b < one → Often (fun i => Record g 0 i ∧ b ≤ r i)) := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun c e => (upperRecord u c (h c)).mp (a c e), (recordGranville u l).mp b⟩
  · rintro ⟨a,b⟩
    exact ⟨fun c e => (upperRecord u c (h c)).mpr (a c e), (recordGranville u l).mpr b⟩

#print axioms recordGranville
#print axioms upperRecord
#print axioms recordBigO
#print axioms recordLimit
#print axioms leader
#print axioms fixedStart
#print axioms barrier
#print axioms globalLeader
#print axioms oftenRecord
#print axioms notOften
#print axioms laterRecord
#print axioms conflict
#print axioms boundedOfLimit
#print axioms boundedOfStrict
#print axioms conflictLimit
#print axioms conflictStrict
#print axioms recordStrict
end Tail64
