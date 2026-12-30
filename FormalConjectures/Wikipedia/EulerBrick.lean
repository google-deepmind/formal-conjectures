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
- [Ko92] Korec, I. *Lower bounds for perfect rational cuboids*, Math. Slovaca **42** (1992),
  565–582.
- [Pl17] Plick, T. A. *A new constraint on perfect cuboids*, Integers **17** (2017), A3, p. 2.
  [PDF](https://math.colgate.edu/~integers/r3/r3.pdf)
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

/-- At least two edges of an Euler brick are divisible by $4$ [Si62]. -/
@[category textbook, AMS 11]
theorem IsEulerBrick.four_dvd {a b c : ℕ+} (h : IsEulerBrick a b c) :
    (4 ∣ (a : ℕ) ∧ 4 ∣ (b : ℕ)) ∨ (4 ∣ (a : ℕ) ∧ 4 ∣ (c : ℕ)) ∨ (4 ∣ (b : ℕ) ∧ 4 ∣ (c : ℕ)) := by
  have key : ∀ x y z : ZMod 16, IsSquare (x ^ 2 + y ^ 2) → IsSquare (x ^ 2 + z ^ 2) →
      IsSquare (y ^ 2 + z ^ 2) → (4 * x = 0 ∧ 4 * y = 0) ∨ (4 * x = 0 ∧ 4 * z = 0) ∨
        (4 * y = 0 ∧ 4 * z = 0) := by
    unfold IsSquare; decide
  have h4 (n : ℕ) (hn : 4 * (n : ZMod 16) = 0) : 4 ∣ n := by
    have : 16 ∣ 4 * n := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact hn)
    omega
  obtain ⟨h₁, h₂, h₃⟩ := h.zmod 16
  rcases key _ _ _ h₁ h₂ h₃ with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  exacts [Or.inl ⟨h4 _ hx, h4 _ hy⟩, Or.inr (Or.inl ⟨h4 _ hx, h4 _ hy⟩),
    Or.inr (Or.inr ⟨h4 _ hx, h4 _ hy⟩)]

set_option synthInstance.maxSize 512 in
/-- At least one edge of an Euler brick is divisible by $9$. [Pl17] states this for perfect
cuboids; the space diagonal is not needed. -/
@[category textbook, AMS 11]
theorem IsEulerBrick.nine_dvd {a b c : ℕ+} (h : IsEulerBrick a b c) :
    9 ∣ (a : ℕ) ∨ 9 ∣ (b : ℕ) ∨ 9 ∣ (c : ℕ) := by
  have key : ∀ x y z : ZMod 27, IsSquare (x ^ 2 + y ^ 2) → IsSquare (x ^ 2 + z ^ 2) →
      IsSquare (y ^ 2 + z ^ 2) → 3 * x = 0 ∨ 3 * y = 0 ∨ 3 * z = 0 := by
    unfold IsSquare; decide +kernel
  have h9 (n : ℕ) (hn : 3 * (n : ZMod 27) = 0) : 9 ∣ n := by
    have : 27 ∣ 3 * n := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact hn)
    omega
  obtain ⟨h₁, h₂, h₃⟩ := h.zmod 27
  rcases key _ _ _ h₁ h₂ h₃ with h | h | h
  exacts [Or.inl (h9 _ h), Or.inr (Or.inl (h9 _ h)), Or.inr (Or.inr (h9 _ h))]

/-- One edge of an Euler brick is divisible by $9$ and a different edge by $3$. [Pl17] states
this for perfect cuboids; the space diagonal is not needed. -/
@[category textbook, AMS 11]
theorem IsEulerBrick.nine_and_three_dvd {a b c : ℕ+} (h : IsEulerBrick a b c) :
    (9 ∣ (a : ℕ) ∧ (3 ∣ (b : ℕ) ∨ 3 ∣ (c : ℕ))) ∨
    (9 ∣ (b : ℕ) ∧ (3 ∣ (a : ℕ) ∨ 3 ∣ (c : ℕ))) ∨
    (9 ∣ (c : ℕ) ∧ (3 ∣ (a : ℕ) ∨ 3 ∣ (b : ℕ))) := by
  have h9 := h.nine_dvd
  have h3 := h.three_dvd
  omega

/-- At least one edge of an Euler brick is divisible by $16$. [Pl17] states this for perfect
cuboids; the space diagonal is not needed. -/
@[category textbook, AMS 11, formal_proof using lean4 at
  "https://github.com/AtmanInfinity/formal-conjectures/blob/eaf5b9f829f66ba0162d9036d7da26182fee3fc1/FormalConjectures/Wikipedia/EulerBrick.lean#L387"]
theorem IsEulerBrick.sixteen_dvd {a b c : ℕ+} (h : IsEulerBrick a b c) :
    16 ∣ (a : ℕ) ∨ 16 ∣ (b : ℕ) ∨ 16 ∣ (c : ℕ) := by
  sorry

/-- One edge of an Euler brick is divisible by $16$ and a different edge by $4$. [Pl17] states
this for perfect cuboids; the space diagonal is not needed. -/
@[category textbook, AMS 11]
theorem IsEulerBrick.sixteen_and_four_dvd {a b c : ℕ+} (h : IsEulerBrick a b c) :
    (16 ∣ (a : ℕ) ∧ (4 ∣ (b : ℕ) ∨ 4 ∣ (c : ℕ))) ∨
    (16 ∣ (b : ℕ) ∧ (4 ∣ (a : ℕ) ∨ 4 ∣ (c : ℕ))) ∨
    (16 ∣ (c : ℕ) ∧ (4 ∣ (a : ℕ) ∨ 4 ∣ (b : ℕ))) := by
  have h16 := h.sixteen_dvd
  have h4 := h.four_dvd
  omega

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

/-- In a perfect cuboid, $17$ divides an edge, a face diagonal or the space diagonal [Pl17]. The
diagonals appear through their squares, which $17$ divides exactly when it divides the diagonal,
since $17$ is prime. -/
@[category textbook, AMS 11]
theorem IsPerfectCuboid.seventeen_dvd {a b c : ℕ+} (h : IsPerfectCuboid a b c) :
    17 ∣ (a : ℕ) ∨ 17 ∣ (b : ℕ) ∨ 17 ∣ (c : ℕ) ∨ 17 ∣ (a : ℕ) ^ 2 + (b : ℕ) ^ 2 ∨
      17 ∣ (a : ℕ) ^ 2 + (c : ℕ) ^ 2 ∨ 17 ∣ (b : ℕ) ^ 2 + (c : ℕ) ^ 2 ∨
      17 ∣ (a : ℕ) ^ 2 + (b : ℕ) ^ 2 + (c : ℕ) ^ 2 := by
  have key : ∀ x y z : ZMod 17, IsSquare (x ^ 2 + y ^ 2) → IsSquare (x ^ 2 + z ^ 2) →
      IsSquare (y ^ 2 + z ^ 2) → IsSquare (x ^ 2 + y ^ 2 + z ^ 2) →
      x = 0 ∨ y = 0 ∨ z = 0 ∨ x ^ 2 + y ^ 2 = 0 ∨ x ^ 2 + z ^ 2 = 0 ∨ y ^ 2 + z ^ 2 = 0 ∨
        x ^ 2 + y ^ 2 + z ^ 2 = 0 := by
    unfold IsSquare; decide
  obtain ⟨h₁, h₂, h₃⟩ := h.1.zmod 17
  simp only [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact key _ _ _ h₁ h₂ h₃ (h.zmod 17)

/-- In a perfect cuboid, $29$ divides an edge, a face diagonal or the space diagonal [Pl17]. The
diagonals appear through their squares, which $29$ divides exactly when it divides the diagonal,
since $29$ is prime. -/
@[category textbook, AMS 11]
theorem IsPerfectCuboid.twenty_nine_dvd {a b c : ℕ+} (h : IsPerfectCuboid a b c) :
    29 ∣ (a : ℕ) ∨ 29 ∣ (b : ℕ) ∨ 29 ∣ (c : ℕ) ∨ 29 ∣ (a : ℕ) ^ 2 + (b : ℕ) ^ 2 ∨
      29 ∣ (a : ℕ) ^ 2 + (c : ℕ) ^ 2 ∨ 29 ∣ (b : ℕ) ^ 2 + (c : ℕ) ^ 2 ∨
      29 ∣ (a : ℕ) ^ 2 + (b : ℕ) ^ 2 + (c : ℕ) ^ 2 := by
  have key : ∀ x y z : ZMod 29, IsSquare (x ^ 2 + y ^ 2) → IsSquare (x ^ 2 + z ^ 2) →
      IsSquare (y ^ 2 + z ^ 2) → IsSquare (x ^ 2 + y ^ 2 + z ^ 2) →
      x = 0 ∨ y = 0 ∨ z = 0 ∨ x ^ 2 + y ^ 2 = 0 ∨ x ^ 2 + z ^ 2 = 0 ∨ y ^ 2 + z ^ 2 = 0 ∨
        x ^ 2 + y ^ 2 + z ^ 2 = 0 := by
    unfold IsSquare; decide +kernel
  obtain ⟨h₁, h₂, h₃⟩ := h.1.zmod 29
  simp only [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact key _ _ _ h₁ h₂ h₃ (h.zmod 29)

/-- In a perfect cuboid, $37$ divides an edge, a face diagonal or the space diagonal [Pl17]. The
diagonals appear through their squares, which $37$ divides exactly when it divides the diagonal,
since $37$ is prime. -/
@[category textbook, AMS 11]
theorem IsPerfectCuboid.thirty_seven_dvd {a b c : ℕ+} (h : IsPerfectCuboid a b c) :
    37 ∣ (a : ℕ) ∨ 37 ∣ (b : ℕ) ∨ 37 ∣ (c : ℕ) ∨ 37 ∣ (a : ℕ) ^ 2 + (b : ℕ) ^ 2 ∨
      37 ∣ (a : ℕ) ^ 2 + (c : ℕ) ^ 2 ∨ 37 ∣ (b : ℕ) ^ 2 + (c : ℕ) ^ 2 ∨
      37 ∣ (a : ℕ) ^ 2 + (b : ℕ) ^ 2 + (c : ℕ) ^ 2 := by
  have key : ∀ X Y Z : ZMod 37, IsSquare X → IsSquare Y → IsSquare Z → IsSquare (X + Y) →
      IsSquare (X + Z) → IsSquare (Y + Z) → IsSquare (X + Y + Z) →
      X = 0 ∨ Y = 0 ∨ Z = 0 ∨ X + Y = 0 ∨ X + Z = 0 ∨ Y + Z = 0 ∨ X + Y + Z = 0 := by
    unfold IsSquare; decide +kernel
  have := Fact.mk (by norm_num : Nat.Prime 37)
  obtain ⟨h₁, h₂, h₃⟩ := h.1.zmod 37
  have := key _ _ _ ⟨_, sq _⟩ ⟨_, sq _⟩ ⟨_, sq _⟩ h₁ h₂ h₃ (h.zmod 37)
  simp only [← ZMod.natCast_eq_zero_iff]
  push_cast
  simpa only [pow_eq_zero_iff two_ne_zero] using this

/-- In a primitive perfect cuboid, whose edges have no common factor, no prime
$p \equiv 3 \pmod 4$ divides the space diagonal. [Ko92, p. 566] shows that every prime divisor
of the space diagonal is $\equiv 1 \pmod 4$; this is the part about primes $p \equiv 3 \pmod 4$.
The space diagonal appears through its square $a^2 + b^2 + c^2$, which $p$ divides exactly when it
divides the space diagonal, since $p$ is prime. Primitivity is needed: multiplying every edge by
$p$ would make $p$ divide the space diagonal. -/
@[category textbook, AMS 11]
theorem IsPerfectCuboid.mod_four_ne_three_of_prime_dvd {a b c : ℕ+} (h : IsPerfectCuboid a b c)
    (hprim : Nat.gcd (Nat.gcd a b) c = 1) {p : ℕ} (hp : p.Prime)
    (hpg : p ∣ (a : ℕ) ^ 2 + (b : ℕ) ^ 2 + (c : ℕ) ^ 2) : p % 4 ≠ 3 := by
  have := Fact.mk hp
  intro h3
  have dvd (x : ℕ) (f : ZMod p) (hf : (x : ZMod p) ^ 2 + f ^ 2 = 0) : p ∣ x := by
    by_contra hx
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := f) (y := (x : ZMod p))
      (by rwa [Ne, ZMod.natCast_eq_zero_iff]) (by linear_combination hf) h3
  have hg : ((a : ℕ) : ZMod p) ^ 2 + ((b : ℕ) : ZMod p) ^ 2 + ((c : ℕ) : ZMod p) ^ 2 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).2 hpg
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩⟩ := h.1.zmod p
  have ha := dvd a f (by rw [sq f, ← hf]; linear_combination hg)
  have hb := dvd b e (by rw [sq e, ← he]; linear_combination hg)
  have hc := dvd c d (by rw [sq d, ← hd]; linear_combination hg)
  have := Nat.dvd_gcd (Nat.dvd_gcd ha hb) hc
  rw [hprim] at this
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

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
