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
# Happy bases

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Happy_number#Happy_bases)

Fix a base $b \ge 2$. Starting from a positive integer $n$, repeatedly replace the number by the
sum of the squares of its digits in base $b$. The number $n$ is *$b$-happy* if this process
eventually reaches $1$. The base $b$ is a *happy base* if every positive integer is $b$-happy.

Bases $2$ and $4$ are happy, and every other base up to $5 \cdot 10^8$ is known not to be happy.
It is an open question whether $2$ and $4$ are the only happy bases.
-/

@[expose] public section

namespace HappyBase

/-- The sum of the squares of the digits of `n` written in base `b`. -/
def sumSqDigits (b n : ℕ) : ℕ := ((Nat.digits b n).map (· ^ 2)).sum

/-- A positive integer `n` is `b`-happy if iterating `sumSqDigits b` starting from `n`
eventually reaches `1`. -/
def IsHappy (b n : ℕ) : Prop := ∃ k : ℕ, (sumSqDigits b)^[k] n = 1

/-- A base `b ≥ 2` is a happy base if every positive integer is `b`-happy. -/
def IsHappyBase (b : ℕ) : Prop := 2 ≤ b ∧ ∀ n : ℕ, 0 < n → IsHappy b n

/--
**Happy bases.** Are $2$ and $4$ the only happy bases?
-/
@[category research open, question, AMS 11]
theorem happy_bases : ∀ b : ℕ, IsHappyBase b ↔ b = 2 ∨ b = 4 := by
  sorry

/-- In base $3$, the number $2$ is sent to $4$ and $4$ is sent back to $2$, so $2$ never
reaches $1$. -/
@[category test, AMS 11]
theorem not_isHappy_three_two : ¬ IsHappy 3 2 := by
  have h2 : sumSqDigits 3 2 = 4 := by decide
  have h4 : sumSqDigits 3 4 = 2 := by decide
  have key : ∀ k : ℕ, (sumSqDigits 3)^[k] 2 = 2 ∨ (sumSqDigits 3)^[k] 2 = 4 := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inr (by rw [h, h2])
      · exact Or.inl (by rw [h, h4])
  rintro ⟨k, hk⟩
  rcases key k with h | h <;> omega

/-- Base $3$ is not a happy base. -/
@[category test, AMS 11]
theorem not_isHappyBase_three : ¬ IsHappyBase 3 :=
  fun h => not_isHappy_three_two (h.2 2 (by norm_num))

/-- $7$ is $10$-happy: $7 \to 49 \to 97 \to 130 \to 10 \to 1$. -/
@[category test, AMS 11]
theorem isHappy_ten_seven : IsHappy 10 7 :=
  ⟨5, by decide⟩

/-- $1$ is $b$-happy in every base. -/
@[category test, AMS 11]
theorem isHappy_one (b : ℕ) : IsHappy b 1 := ⟨0, rfl⟩


end HappyBase
