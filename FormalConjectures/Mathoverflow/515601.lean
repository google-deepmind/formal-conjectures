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
# Mathoverflow 515601: Expressing decimal digit deletion using floor and arithmetic

Let $d$ delete every digit $7$ from the decimal expansion of a natural number, for example
$d(2798)=298$ and $d(7)=0$. Let $G$ be the smallest set of functions from the natural numbers to
the real numbers containing all real constants and the identity, and closed under addition,
multiplication, negation, taking integer parts, and taking reciprocals of functions that never
vanish. The question is whether $d$ belongs to $G$.

*References:*
- [mathoverflow/515601](https://mathoverflow.net/questions/515601).
- Asked by [*Dattier*](https://mathoverflow.net/users/110301/dattier).
-/

@[expose] public section

namespace Mathoverflow515601

/-- Delete every decimal digit $7$ from $n$. The empty result is interpreted as $0$. -/
def lipogram (n : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 n).filter (fun a => a != 7))

/-- The smallest class of functions $\mathbb N\to\mathbb R$ containing the real constants and
the identity and closed under the listed operations. The integer part is the floor function. -/
inductive Generated : (ℕ → ℝ) → Prop
  | const (c : ℝ) : Generated (fun _ => c)
  | id : Generated (fun n => (n : ℝ))
  | add {f g : ℕ → ℝ} : Generated f → Generated g → Generated (fun n => f n + g n)
  | mul {f g : ℕ → ℝ} : Generated f → Generated g → Generated (fun n => f n * g n)
  | neg {g : ℕ → ℝ} : Generated g → Generated (fun n => -g n)
  | floor {g : ℕ → ℝ} : Generated g → Generated (fun n => (⌊g n⌋ : ℝ))
  | inv {g : ℕ → ℝ} : Generated g → (∀ n, g n ≠ 0) → Generated (fun n => 1 / g n)

/-- Can the function deleting every decimal digit $7$ be generated from constants and the
identity by addition, multiplication, negation, floor, and reciprocal of nowhere-zero
functions? -/
@[category research open, question, AMS 3 11]
theorem mathoverflow_515601 :
    Generated (fun n => (lipogram n : ℝ)) := by
  sorry

/-- Deleting the digits $7$ from $2798$ gives $298$, and deleting them from $7$ gives $0$. -/
@[category test, AMS 11]
theorem lipogram_examples : lipogram 2798 = 298 ∧ lipogram 7 = 0 := by
  norm_num [lipogram, Nat.ofDigits]

end Mathoverflow515601
