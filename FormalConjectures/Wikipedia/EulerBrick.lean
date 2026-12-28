/-
Copyright 2025 The Formal Conjectures Authors.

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
# Open questions regarding the existence of Euler bricks

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Euler_brick)
- [stackexchange](https://math.stackexchange.com/questions/2264401/euler-bricks-and-the-4th-dimension)
- [Sh12] Sharipov, Ruslan. Perfect cuboids and irreducible polynomials. https://arxiv.org/abs/1108.5348
-/

@[expose] public section

namespace EulerBrick

/--
An **Euler brick** is a rectangular cuboid where all edges and face diagonals have integer lengths.
-/
def IsEulerBrick (a b c : ℕ+) : Prop :=
  IsSquare (a^2 + b^2) ∧ IsSquare (a^2 + c^2) ∧ IsSquare (b^2 + c^2)

/--
A **perfect cuboid** is an Euler brick with an integer space diagonal.
-/
def IsPerfectCuboid (a b c : ℕ+) : Prop :=
  IsEulerBrick a b c ∧ IsSquare (a^2 + b^2 + c^2)

/--
Generalization of an Euler brick to $n$-dimensional space.
-/
def IsEulerHyperBrick (n : ℕ) (sides : Fin n → ℕ+) : Prop :=
  Pairwise fun i j ↦ IsSquare ((sides i)^2 + (sides j)^2)

/--
Is there a perfect Euler brick?
-/
@[category research open, question, AMS 11]
theorem perfect_euler_brick_existence :
    ∃ a b c : ℕ+, IsPerfectCuboid a b c := by
  sorry

/--
Is there an Euler brick in $4$-dimensional space?
-/
@[category research open, question, AMS 11]
theorem four_dim_euler_brick_existence :
    ∃ sides : Fin 4 → ℕ+, IsEulerHyperBrick 4 sides:= by
  sorry

/--
Is there an Euler brick in $n$-dimensional space for any $n > 3$?
-/
@[category research open, question, AMS 11]
theorem n_dim_euler_brick_existence :
∀ n > 3, ∃ sides : Fin n → ℕ+, IsEulerHyperBrick n sides := by
  sorry

section NecessaryConditions

/-! ### Necessary conditions from modular arithmetic

Classical congruence obstructions: reducing the defining equations modulo a small prime shows
that some edge of every Euler brick (or perfect cuboid) is divisible by that prime.

*References:*
- [Si62] Sierpiński, W. *Pythagorean Triangles*, Yeshiva University, 1962, p. 106.
- [Kr45] Kraitchik, M. *On certain rational cuboids*, Scripta Math. **11** (1945).
-/

/-- A square of positive integers stays a square after casting to `ZMod n`. -/
@[category API, AMS 11]
lemma isSquare_zmod_of_isSquare {x : ℕ+} (h : IsSquare x) (n : ℕ) :
    IsSquare ((x : ℕ) : ZMod n) :=
  (h.map PNat.coeMonoidHom).map (Nat.castRingHom (ZMod n))

/-- An Euler brick gives three sums of two squares that are squares in `ZMod n`. -/
@[category API, AMS 11]
lemma IsEulerBrick.zmod {a b c : ℕ+} (h : IsEulerBrick a b c) (n : ℕ) :
    IsSquare (((a : ℕ) : ZMod n) ^ 2 + ((b : ℕ) : ZMod n) ^ 2) ∧
    IsSquare (((a : ℕ) : ZMod n) ^ 2 + ((c : ℕ) : ZMod n) ^ 2) ∧
    IsSquare (((b : ℕ) : ZMod n) ^ 2 + ((c : ℕ) : ZMod n) ^ 2) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact ⟨by simpa using isSquare_zmod_of_isSquare h₁ n,
    by simpa using isSquare_zmod_of_isSquare h₂ n, by simpa using isSquare_zmod_of_isSquare h₃ n⟩

/-- A perfect cuboid also gives a sum of three squares that is a square in `ZMod n`. -/
@[category API, AMS 11]
lemma IsPerfectCuboid.zmod {a b c : ℕ+} (h : IsPerfectCuboid a b c) (n : ℕ) :
    IsSquare (((a : ℕ) : ZMod n) ^ 2 + ((b : ℕ) : ZMod n) ^ 2 + ((c : ℕ) : ZMod n) ^ 2) := by
  simpa using isSquare_zmod_of_isSquare h.2 n

/-- The brick with edges $44, 117, 240$ (Halcke, 1719) is an Euler brick. -/
@[category test, AMS 11]
theorem isEulerBrick_44_117_240 : IsEulerBrick 44 117 240 :=
  ⟨⟨125, rfl⟩, ⟨244, rfl⟩, ⟨267, rfl⟩⟩

/-- The brick with edges $44, 117, 240$ is not a perfect cuboid: its squared space diagonal
$73225$ is $5$ modulo $7$, which is not a square modulo $7$. -/
@[category test, AMS 11]
theorem not_isPerfectCuboid_44_117_240 : ¬ IsPerfectCuboid 44 117 240 := by
  intro h
  have := h.zmod 7
  revert this
  unfold IsSquare
  decide

/-- At least two edges of an Euler brick are divisible by $3$ [Si62]. -/
@[category textbook, AMS 11]
theorem IsEulerBrick.three_dvd {a b c : ℕ+} (h : IsEulerBrick a b c) :
    (3 ∣ (a : ℕ) ∧ 3 ∣ (b : ℕ)) ∨ (3 ∣ (a : ℕ) ∧ 3 ∣ (c : ℕ)) ∨ (3 ∣ (b : ℕ) ∧ 3 ∣ (c : ℕ)) := by
  have key : ∀ x y z : ZMod 3, IsSquare (x ^ 2 + y ^ 2) → IsSquare (x ^ 2 + z ^ 2) →
      IsSquare (y ^ 2 + z ^ 2) → (x = 0 ∧ y = 0) ∨ (x = 0 ∧ z = 0) ∨ (y = 0 ∧ z = 0) := by
    unfold IsSquare; decide
  obtain ⟨h₁, h₂, h₃⟩ := h.zmod 3
  simpa [ZMod.natCast_eq_zero_iff] using key _ _ _ h₁ h₂ h₃

set_option synthInstance.maxSize 512 in
/-- At least one edge of an Euler brick is divisible by $5$. [Kr45] states this for perfect
cuboids; the space diagonal is not needed. -/
@[category textbook, AMS 11]
theorem IsEulerBrick.five_dvd {a b c : ℕ+} (h : IsEulerBrick a b c) :
    5 ∣ (a : ℕ) ∨ 5 ∣ (b : ℕ) ∨ 5 ∣ (c : ℕ) := by
  have key : ∀ x y z : ZMod 5, IsSquare (x ^ 2 + y ^ 2) → IsSquare (x ^ 2 + z ^ 2) →
      IsSquare (y ^ 2 + z ^ 2) → x = 0 ∨ y = 0 ∨ z = 0 := by
    unfold IsSquare; decide
  obtain ⟨h₁, h₂, h₃⟩ := h.zmod 5
  simpa [ZMod.natCast_eq_zero_iff] using key _ _ _ h₁ h₂ h₃

set_option synthInstance.maxSize 512 in
/-- At least one edge of an Euler brick is divisible by $11$ [Si62]. -/
@[category textbook, AMS 11]
theorem IsEulerBrick.eleven_dvd {a b c : ℕ+} (h : IsEulerBrick a b c) :
    11 ∣ (a : ℕ) ∨ 11 ∣ (b : ℕ) ∨ 11 ∣ (c : ℕ) := by
  have key : ∀ x y z : ZMod 11, IsSquare (x ^ 2 + y ^ 2) → IsSquare (x ^ 2 + z ^ 2) →
      IsSquare (y ^ 2 + z ^ 2) → x = 0 ∨ y = 0 ∨ z = 0 := by
    unfold IsSquare; decide
  obtain ⟨h₁, h₂, h₃⟩ := h.zmod 11
  simpa [ZMod.natCast_eq_zero_iff] using key _ _ _ h₁ h₂ h₃

set_option synthInstance.maxSize 512 in
/-- At least one edge of a perfect cuboid is divisible by $7$ [Kr45]. -/
@[category textbook, AMS 11]
theorem IsPerfectCuboid.seven_dvd {a b c : ℕ+} (h : IsPerfectCuboid a b c) :
    7 ∣ (a : ℕ) ∨ 7 ∣ (b : ℕ) ∨ 7 ∣ (c : ℕ) := by
  have key : ∀ x y z : ZMod 7, IsSquare (x ^ 2 + y ^ 2) → IsSquare (x ^ 2 + z ^ 2) →
      IsSquare (y ^ 2 + z ^ 2) → IsSquare (x ^ 2 + y ^ 2 + z ^ 2) → x = 0 ∨ y = 0 ∨ z = 0 := by
    unfold IsSquare; decide
  obtain ⟨h₁, h₂, h₃⟩ := h.1.zmod 7
  simpa [ZMod.natCast_eq_zero_iff] using key _ _ _ h₁ h₂ h₃ (h.zmod 7)

set_option synthInstance.maxSize 512 in
/-- At least one edge of a perfect cuboid is divisible by $19$ [Kr45]. -/
@[category textbook, AMS 11]
theorem IsPerfectCuboid.nineteen_dvd {a b c : ℕ+} (h : IsPerfectCuboid a b c) :
    19 ∣ (a : ℕ) ∨ 19 ∣ (b : ℕ) ∨ 19 ∣ (c : ℕ) := by
  have key : ∀ x y z : ZMod 19, IsSquare (x ^ 2 + y ^ 2) → IsSquare (x ^ 2 + z ^ 2) →
      IsSquare (y ^ 2 + z ^ 2) → IsSquare (x ^ 2 + y ^ 2 + z ^ 2) → x = 0 ∨ y = 0 ∨ z = 0 := by
    unfold IsSquare; decide
  obtain ⟨h₁, h₂, h₃⟩ := h.1.zmod 19
  simpa [ZMod.natCast_eq_zero_iff] using key _ _ _ h₁ h₂ h₃ (h.zmod 19)

/-- In a perfect cuboid, $13$ divides an edge or the space diagonal [Kr45]. Here the space
diagonal appears through its square $a^2 + b^2 + c^2$, which $13$ divides exactly when it
divides the space diagonal, since $13$ is prime. -/
@[category textbook, AMS 11]
theorem IsPerfectCuboid.thirteen_dvd {a b c : ℕ+} (h : IsPerfectCuboid a b c) :
    13 ∣ (a : ℕ) ∨ 13 ∣ (b : ℕ) ∨ 13 ∣ (c : ℕ) ∨ 13 ∣ (a : ℕ) ^ 2 + (b : ℕ) ^ 2 + (c : ℕ) ^ 2 := by
  have key : ∀ x y z : ZMod 13, IsSquare (x ^ 2 + y ^ 2) → IsSquare (x ^ 2 + z ^ 2) →
      IsSquare (y ^ 2 + z ^ 2) → IsSquare (x ^ 2 + y ^ 2 + z ^ 2) →
      x = 0 ∨ y = 0 ∨ z = 0 ∨ x ^ 2 + y ^ 2 + z ^ 2 = 0 := by
    unfold IsSquare; decide
  obtain ⟨h₁, h₂, h₃⟩ := h.1.zmod 13
  simp only [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact key _ _ _ h₁ h₂ h₃ (h.zmod 13)

end NecessaryConditions

section Cuboid

open Polynomial

/-  **Cuboid conjectures**:
The three Cuboid conjectures ask if certain families of polynomials are always irreducible.
If all hold, this implies the nonexistence of a perfect Euler brick.
-/

/-- Pairs of natural numbers for which the first Cuboid polynomial is irreducible. -/
def CuboidOneFor (a b : ℤ) : Prop :=
  Irreducible (X ^ 8 + C (6 * (a ^ 2 - b ^ 2)) * X ^ 6
    + C (b ^ 4 - 4 * a ^ 2 * b ^ 2 + a ^ 4) * X ^ 4
    - C (6 * a ^ 2 * b ^ 2 * (a ^ 2 - b ^ 2)) * X ^ 2 + C (a ^ 4 * b ^ 4))

/-- *First Cuboid conjecture*: For all positive coprime integers $a$, $b$ with $a ≠ b$,
the polynomial of the first Cuboid polynomial is irreducible. -/
def CuboidOne : Prop := ∀ ⦃a b : ℤ⦄, gcd a b = 1 → 0 < a → 0 < b → a ≠ b → CuboidOneFor a b


set_option linter.style.formal_proof_palomar false in
/--
The first Cuboid conjecture

The DeepMind prover agent has found a formal proof of this statement.

An (independent) informal solution can be found here:
*Reference:* [arxiv/2510.11768](https://arxiv.org/abs/2510.11768) **Irreducibility of the Cuboid Polynomial P_{a,u}(t) via a Rank-Zero Elliptic Curve** by *Valery Asiryan*
-/
@[category research solved, AMS 12, formal_proof using formal_conjectures at
"https://github.com/google-deepmind/formal-conjectures/blob/34c93bbad127a9a5354b9d53478d338eb65edb88/FormalConjectures/Wikipedia/EulerBrick.lean#L1804",
  formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-08-20-000005"]
theorem cuboidOne : CuboidOne := by
  sorry

/-- Pairs of natural numbers for which the second Cuboid polynomial is irreducible. -/
def CuboidTwoFor (a b : ℤ) : Prop :=
  Irreducible (X ^ 10 + C ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2)) * X ^ 8
    + C ((b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8)) * X ^ 6
    - C (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6
    + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8))
    * X ^ 4 - C (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2))
    * X ^ 2 - C (b ^ 10 * a ^ 10))

/-- *Second Cuboid conjecture*: For all positive coprime integers $a$, $b$ with $a ≠ b$,
the polynomial of the second Cuboid polynomial is irreducible. -/
def CuboidTwo : Prop := ∀ ⦃a b : ℕ⦄, a.Coprime b → 0 < a → 0 < b → a ≠ b → CuboidTwoFor a b

/-- The second Cuboid conjecture -/
@[category research open, AMS 12]
theorem cuboidTwo : CuboidTwo := by
  sorry

/-- Triplets of natural numbers for which the third Cuboid polynomial is irreducible. -/
def CuboidThreeFor (a b c : ℤ) : Prop :=
  Irreducible (X ^ 12 + C (6 * c ^ 2 - 2 * a ^ 2 - 2 * b ^ 2) * X ^ 10
    + C (c ^ 4 + b ^ 4 + a ^ 4 + 4 * a ^ 2 * c ^ 2 + 4 * b ^ 2 * c ^ 2 - 12 * b ^ 2 * a ^ 2)
    * X ^ 8 + C (6 * a ^ 4 * c ^ 2 + 6 * c ^ 2 * b ^ 4 - 8 * a ^ 2 * b ^ 2 * c ^ 2
    - 2 * c ^ 4 * a ^ 2 - 2 * c ^ 4 * b ^ 2 - 2 * a ^ 4 * b ^ 2 - 2 * b ^ 4 * a ^ 2)
    * X ^ 6 + C (4 * c ^ 2 * b ^ 4 * a ^ 2 + 4 * a ^ 4 * c ^ 2 * b ^ 2
    - 12 * c ^ 4 * a ^ 2 * b ^ 2 + c ^ 4 * a ^ 4 + c ^ 4 * b ^ 4 + a ^ 4 * b ^ 4) * X ^ 4
    + C (6 * a ^ 4 * c ^ 2 * b ^ 4 - 2 * c ^ 4 * a ^ 4 * b ^ 2 - 2 * c ^ 4 * a ^ 2 * b ^ 4)
    * X ^ 2 + C (c ^ 4 * a ^ 4 * b ^ 4))

/-- *Third Cuboid conjecture*:
For all positive, pairwise different coprime integers $a, b, c$ with $b * c ≠ a ^ 2$
and $a * c ≠ b ^ 2$, the polynomial of the third Cuboid polynomial is irreducible. -/
def CuboidThree : Prop := ∀ ⦃a b c : ℤ⦄, gcd a (gcd b c) = 1 → 0 < a → 0 < b →
  0 < c → a ≠ b → b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 → CuboidThreeFor a b c

/-- The third Cuboid conjecture -/
@[category research open, AMS 12]
theorem cuboidThree : CuboidThree := by
  sorry

/-- In [Sh12], Ruslan notes that a perfect Euler brick does not exist
if all three Cuboid conjectures hold. -/
@[category research solved, AMS 12, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000047"]
theorem cuboid_perfect_euler_brick (h₁ : CuboidOne) (h₂ : CuboidTwo) (h₃ : CuboidThree) :
    ¬ ∃ a b c : ℕ+, IsPerfectCuboid a b c := by
  sorry

end Cuboid

end EulerBrick
