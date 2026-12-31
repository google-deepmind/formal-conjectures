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
# The Unlimiting Unleashing Hypothesis Conjecture (UUHC)

Kyeonghun Min, [UUHC](https://hexagonmath.org/2612.06354v4),
Definition 2.1 and Conjecture 3.4, pp. 3–5.

One nonempty word acts on all rows before the path products are formed.
Both trees use the same binary operation. Each leaf and each internal node
chooses its own nonempty word. We use the basic domain rule throughout.
-/

@[expose] public section

noncomputable section
namespace UUHC

inductive Unary where
  | power (k : ℤ)
  | tower (h : ℤ)

abbrev Word := List Unary
abbrev Support := Finset ℤ

inductive Op where
  | add
  | mul

def Op.apply {F : Type*} [Add F] [Mul F] : Op → F → F → F
  | .add => (· + ·)
  | .mul => (· * ·)

abbrev Step (F : Type*) := Unary → F → F → Prop
abbrev Transition (F : Type*) := F → F → Prop

variable {F : Type*}

/-- Every step must be defined at the preceding output. -/
def Runs (R : Step F) : Word → F → F → Prop
  | [], a, b => a = b
  | f :: fs, a, b => ∃ z, R f a z ∧ Runs R fs z b

/-- One nonempty chain. Unlike the common word, it can vary at each node. -/
def Reach (R : Step F) (a b : F) : Prop :=
  ∃ w : Word, w ≠ [] ∧ Runs R w a b

/-- Section 3. Disjointness prevents repeated endpoints at a binary node.
The common path products are supplied by $X$. Every leaf and every node has a transition. -/
inductive Tree (combine : F → F → F) (R : Transition F) (X : ℤ → F) :
    Support → F → Prop where
  | leaf (s : ℤ) {z : F} : R (X s) z → Tree combine R X {s} z
  | node {S T : Support} {a b z : F} :
      Tree combine R X S a → Tree combine R X T b → Disjoint S T →
      R (combine a b) z → Tree combine R X (S ∪ T) z

variable [Zero F]

def Complementary (combine : F → F → F) (R : Transition F) (X : ℤ → F) (K : Support) : Prop :=
  ∀ S : Support, S ⊆ K → S.Nonempty → (K \ S).Nonempty →
    ∀ z : F, z ≠ 0 → Tree combine R X S z → ¬ Tree combine R X (K \ S) z

/-- Positive levels use the same base and the principal complex logarithm. -/
def tower (a : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => Complex.exp (tower a n * Complex.log a)

/-- Height $0$ only anchors the recurrence. At height $-1$ the output is zero.
The basic rule excludes tetration at a zero base. -/
def Allows : Unary → ℂ → Prop
  | .power k, a => k ≠ 0 ∧ (a ≠ 0 ∨ 0 < k)
  | .tower h, a => a ≠ 0 ∧ (0 < h ∨ h = -1)

def raw : Unary → ℂ → ℂ
  | .power k, a => a ^ k
  | .tower h, a => by
      classical
      exact if a = 0 ∨ h = -1 then 0 else tower a h.toNat

/-- A step must satisfy its domain condition at the current input. -/
def Action : Step ℂ := fun f a b => Allows f a ∧ raw f a = b

abbrev Basic := Reach Action

/-- Arithmetic result of a word. An admissible word must also have a Runs derivation. -/
def result (w : Word) (a : ℂ) : ℂ := w.foldl (fun z f => raw f z) a

def degree (n : ℕ) : ℕ := 2 ^ (n - 1)

/-- The primitive root $\exp(2\pi i/2^n)$. -/
def zeta (n : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (2 : ℂ) ^ n)
abbrev Coord (n : ℕ) := Fin (degree n) → ℤ

def ofCoords (n : ℕ) (c : Coord n) : ℂ :=
  ∑ h : Fin (degree n), (c h : ℂ) * zeta n ^ h.val

/-- Membership in $R_n = \mathbb{Z}[\zeta_{2^n}]$ using its integral power basis. -/
def InR (n : ℕ) (z : ℂ) : Prop := ∃ c : Coord n, ofCoords n c = z
def InRInf (z : ℂ) : Prop := ∃ n : ℕ, 1 ≤ n ∧ InR n z

/-- Both endpoints of the path from $0$ to $s$ are included. -/
def path (s : ℤ) : Support := Finset.Icc (min 0 s) (max 0 s)
def visited (K : Support) : Support := K.biUnion path

def Endpoints (K : Support) : Prop := K.Nonempty ∧ 0 ∉ K

structure Frame where
  n : ℕ
  t : ℂ
  W : ℂ

def Frame.Valid (P : Frame) : Prop :=
  1 ≤ P.n ∧ InR P.n P.t ∧ InR P.n P.W ∧ P.W ≠ 0

/-- Bézout form of $tR + WR = R$ at the original level. -/
def Frame.Primitive (P : Frame) : Prop :=
  ∃ a b : ℂ, InR P.n a ∧ InR P.n b ∧ P.t * a + P.W * b = 1

def Frame.w (P : Frame) (j : ℤ) : ℂ := P.t + (j : ℂ) * P.W
def Frame.z (P : Frame) (C : Word) (j : ℤ) : ℂ := result C (P.w j)

/-- The product uses the transformed rows $z_j$, before the coefficient test. -/
def Frame.X (P : Frame) (C : Word) (s : ℤ) : ℂ := ∏ j ∈ path s, P.z C j

/-- The exponent $p$ can be negative. The test uses the least positive $e$. -/
def RowExponent (w z : ℂ) (e : ℕ) : Prop :=
  0 < e ∧ ∃ p : ℤ, p ≠ 0 ∧ z ^ e = w ^ p

def LeastExponent (w z : ℂ) (e : ℕ) : Prop :=
  RowExponent w z e ∧ ∀ i : ℕ, RowExponent w z i → e ≤ i

/-- The inverse convention is confined to the coefficient test. -/
def testValue (z : ℂ) (e : ℕ) : ℂ := by
  classical
  exact if InRInf (z ^ e) then z ^ e else (z ^ e)⁻¹

def GoodPair (x y : ℤ) : Prop :=
  Nat.Coprime x.natAbs y.natAbs ∧ ¬ x.natAbs ∣ y.natAbs ∧ ¬ y.natAbs ∣ x.natAbs

/-- Distinct positions include different basis indices of the same row.
The index set J counts an overlapping visit only once. -/
def CoeffTest {q : ℕ} (J : Support) (c : ℤ → Coord q) : Prop :=
  ∀ j ∈ J, ∀ k ∈ J, ∀ h b : Fin (degree q),
    (j ≠ k ∨ h ≠ b) → c j h ≠ 0 → c k b ≠ 0 → GoodPair (c j h) (c k b)

def RowTable (P : Frame) (C : Word) (J : Support) (e : ℤ → ℕ)
    {q : ℕ} (c : ℤ → Coord q) : Prop :=
  ∀ j ∈ J, LeastExponent (P.w j) (P.z C j) (e j) ∧
    ofCoords q (c j) = testValue (P.z C j) (e j)

def Initial (P : Frame) (C : Word) (K : Support) : Prop :=
  ∀ j ∈ visited K, Runs Action C (P.w j) (P.z C j)

/-- Definition 2.1, p. 3. A single fixed $C$ is used for all rows of both trees.
The coefficient test uses the original level $q = n$. -/
structure Admissible (P : Frame) (C : Word) (K : Support) : Prop where
  valid : P.Valid
  ends : Endpoints K
  nonempty : C ≠ []
  defined : Initial P C K
  original : ∀ j ∈ visited K, P.w j ≠ 0
  output : ∀ j ∈ visited K, P.z C j ≠ 0
  distinct : ∀ j ∈ visited K, ∀ k ∈ visited K, j ≠ k → P.z C j ≠ P.z C k
  coeff : ∃ e : ℤ → ℕ, ∃ c : ℤ → Coord P.n, RowTable P C (visited K) e c ∧
    CoeffTest (visited K) c
  primitive : P.Primitive

/-- **UUHC, Conjecture 3.4.** For every primitive admissible system and either
choice of $+$ or $\times$, expressions on $S$ and $K \setminus S$ cannot have
a common nonzero value when both supports are nonempty. -/
@[category research open, AMS 11 12]
theorem unlimiting_unleashing_hypothesis_conjecture :
    ∀ (P : Frame) (C : Word) (K : Support), Admissible P C K →
      ∀ op : Op, Complementary op.apply Basic (P.X C) K := by
  sorry

end UUHC
end
